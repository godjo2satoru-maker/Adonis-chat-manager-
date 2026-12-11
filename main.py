import asyncio
import html
import logging
import logging.handlers
import os
import re
import shutil
import sqlite3
import tempfile
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from typing import Any, Awaitable, Callable, Dict, List, Optional, Set, Tuple

from aiogram import BaseMiddleware, Bot, Dispatcher, F
from aiogram.enums import ChatType, MessageEntityType, ParseMode
from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError, TelegramRetryAfter
from aiogram.filters import Command
from aiogram.types import (
    CallbackQuery,
    ChatPermissions,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
)
from cachetools import TTLCache
# ... existing code ...
    bot_admin_cache_ttl_seconds: int = 60
    backup_interval_seconds: int = _env_int("BACKUP_INTERVAL_SECONDS", 86400)
    captcha_timeout_seconds: int = _env_int("CAPTCHA_TIMEOUT_SECONDS", 120)
    max_warns: int = 3
# ... existing code ...
_last_moderation_call = 0.0
_bg_tasks: Set[asyncio.Task[Any]] = set()
_awaiting_db_restore = False
_pending_captchas: Dict[Tuple[int, int], Tuple[asyncio.Task[Any], int]] = {}
_whitelist_cache: Dict[int, Set[str]] = {}
_stopwords_cache: Dict[int, Set[str]] = {}
_synced_chats: Set[int] = set()

LINK_PATTERN = re.compile(r"(https?://[^\s]+|(?:t\.me|telegram\.me|wa\.me|bit\.ly|clck\.ru)/[^\s]+)", re.IGNORECASE)
MENTION_PATTERN = re.compile(r"@[a-zA-Z0-9_]{5,}")
_WORD_TOKEN_PATTERN = re.compile(r"[A-Za-zА-Яа-яЁё0-9]+")
# ... existing code ...
_TEXT_CMD_PATTERN = re.compile(
    r"^(бан|ban|кик|kick|мут|mute|размут|анмут|unmute|варн|пред|warn|анварн|unwarn|разбан|анбан|unban|репорт|жалоба|инфо|профиль|стата|info)(?:\s+(.*))?$",
    re.IGNORECASE,
)


def _create_tables_on_conn(conn: sqlite3.Connection) -> None:
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS warns (
            chat_id INTEGER NOT NULL,
            user_id INTEGER NOT NULL,
            count INTEGER NOT NULL DEFAULT 0,
            updated_at TEXT NOT NULL,
            PRIMARY KEY (chat_id, user_id)
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS bans (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            banned_at TEXT NOT NULL,
            user_name TEXT NOT NULL,
            user_id INTEGER NOT NULL,
            chat_id INTEGER NOT NULL,
            chat_title TEXT NOT NULL,
            reason TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS users (
            chat_id INTEGER NOT NULL,
            user_id INTEGER NOT NULL,
            username TEXT,
            full_name TEXT NOT NULL,
            messages_count INTEGER NOT NULL DEFAULT 0,
            words_count INTEGER NOT NULL DEFAULT 0,
            first_seen TEXT NOT NULL,
            last_seen TEXT NOT NULL,
            PRIMARY KEY (chat_id, user_id)
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS whitelist (
            chat_id INTEGER NOT NULL,
            entry TEXT NOT NULL,
            PRIMARY KEY (chat_id, entry)
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS stopwords (
            chat_id INTEGER NOT NULL,
            word TEXT NOT NULL,
            PRIMARY KEY (chat_id, word)
        )
        """
    )


def _init_db_sync() -> None:
    conn = sqlite3.connect(CFG.db_path)
    try:
        _create_tables_on_conn(conn)
        conn.commit()
    finally:
        conn.close()
# ... existing code ...
async def db_get_last_bans(chat_id: Optional[int], limit: int = 10) -> List[Dict[str, Any]]:
    async with _db_lock:
        return await asyncio.to_thread(_get_last_bans_sync, chat_id, limit)


def _upsert_user_sync(
    chat_id: int,
    user_id: int,
    username: Optional[str],
    full_name: str,
    msg_inc: int,
    words_inc: int,
) -> None:
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    conn = sqlite3.connect(CFG.db_path)
    try:
        conn.execute(
            """
            INSERT INTO users (chat_id, user_id, username, full_name, messages_count, words_count, first_seen, last_seen)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(chat_id, user_id) DO UPDATE SET
                username = excluded.username,
                full_name = excluded.full_name,
                messages_count = users.messages_count + excluded.messages_count,
                words_count = users.words_count + excluded.words_count,
                last_seen = excluded.last_seen
            """,
            (chat_id, user_id, username, full_name, msg_inc, words_inc, now_str, now_str),
        )
        conn.commit()
    finally:
        conn.close()


async def db_upsert_user(chat_id: int, user, msg_inc: int = 0, words_inc: int = 0) -> None:
    if not user or getattr(user, "is_bot", False):
        return
    async with _db_lock:
        try:
            await asyncio.to_thread(
                _upsert_user_sync,
                chat_id,
                user.id,
                user.username,
                user.full_name,
                msg_inc,
                words_inc,
            )
        except Exception as e:
            logger.error(f"Failed to upsert user: {e}")


def _get_user_profile_sync(chat_id: int, user_id: int) -> Dict[str, Any]:
    conn = sqlite3.connect(CFG.db_path)
    try:
        user_row = conn.execute(
            """
            SELECT username, full_name, messages_count, words_count, first_seen, last_seen
            FROM users
            WHERE chat_id = ? AND user_id = ?
            """,
            (chat_id, user_id),
        ).fetchone()
        warn_row = conn.execute(
            "SELECT count FROM warns WHERE chat_id = ? AND user_id = ?",
            (chat_id, user_id),
        ).fetchone()
        chat_bans = conn.execute(
            "SELECT COUNT(*) FROM bans WHERE chat_id = ? AND user_id = ?",
            (chat_id, user_id),
        ).fetchone()[0]
        total_bans = conn.execute(
            "SELECT COUNT(*) FROM bans WHERE user_id = ?",
            (user_id,),
        ).fetchone()[0]
        return {
            "username": user_row[0] if user_row else None,
            "full_name": user_row[1] if user_row else None,
            "messages_count": user_row[2] if user_row else 0,
            "words_count": user_row[3] if user_row else 0,
            "first_seen": user_row[4] if user_row else None,
            "last_seen": user_row[5] if user_row else None,
            "warns": warn_row[0] if warn_row else 0,
            "chat_bans": chat_bans,
            "total_bans": total_bans,
        }
    finally:
        conn.close()


async def db_get_user_profile(chat_id: int, user_id: int) -> Dict[str, Any]:
    async with _db_lock:
        return await asyncio.to_thread(_get_user_profile_sync, chat_id, user_id)


def _get_whitelist_sync(chat_id: int) -> Set[str]:
    conn = sqlite3.connect(CFG.db_path)
    try:
        rows = conn.execute("SELECT entry FROM whitelist WHERE chat_id = ?", (chat_id,)).fetchall()
        return {r[0] for r in rows}
    finally:
        conn.close()


async def db_get_whitelist(chat_id: int) -> Set[str]:
    cached = _whitelist_cache.get(chat_id)
    if cached is not None:
        return cached
    async with _db_lock:
        entries = await asyncio.to_thread(_get_whitelist_sync, chat_id)
    _whitelist_cache[chat_id] = entries
    return entries


def _add_whitelist_sync(chat_id: int, entry: str) -> bool:
    conn = sqlite3.connect(CFG.db_path)
    try:
        cur = conn.execute("INSERT OR IGNORE INTO whitelist (chat_id, entry) VALUES (?, ?)", (chat_id, entry))
        conn.commit()
        return cur.rowcount > 0
    finally:
        conn.close()


async def db_add_whitelist(chat_id: int, entry: str) -> bool:
    async with _db_lock:
        added = await asyncio.to_thread(_add_whitelist_sync, chat_id, entry)
    _whitelist_cache.pop(chat_id, None)
    return added


def _del_whitelist_sync(chat_id: int, entry: str) -> bool:
    conn = sqlite3.connect(CFG.db_path)
    try:
        cur = conn.execute("DELETE FROM whitelist WHERE chat_id = ? AND entry = ?", (chat_id, entry))
        conn.commit()
        return cur.rowcount > 0
    finally:
        conn.close()


async def db_del_whitelist(chat_id: int, entry: str) -> bool:
    async with _db_lock:
        removed = await asyncio.to_thread(_del_whitelist_sync, chat_id, entry)
    _whitelist_cache.pop(chat_id, None)
    return removed


def _get_stopwords_sync(chat_id: int) -> Set[str]:
    conn = sqlite3.connect(CFG.db_path)
    try:
        rows = conn.execute("SELECT word FROM stopwords WHERE chat_id = ?", (chat_id,)).fetchall()
        return {r[0] for r in rows}
    finally:
        conn.close()


async def db_get_stopwords(chat_id: int) -> Set[str]:
    cached = _stopwords_cache.get(chat_id)
    if cached is not None:
        return cached
    async with _db_lock:
        words = await asyncio.to_thread(_get_stopwords_sync, chat_id)
    _stopwords_cache[chat_id] = words
    return words


def _add_stopword_sync(chat_id: int, word: str) -> bool:
    conn = sqlite3.connect(CFG.db_path)
    try:
        cur = conn.execute("INSERT OR IGNORE INTO stopwords (chat_id, word) VALUES (?, ?)", (chat_id, word))
        conn.commit()
        return cur.rowcount > 0
    finally:
        conn.close()


async def db_add_stopword(chat_id: int, word: str) -> bool:
    async with _db_lock:
        added = await asyncio.to_thread(_add_stopword_sync, chat_id, word)
    _stopwords_cache.pop(chat_id, None)
    return added


def _del_stopword_sync(chat_id: int, word: str) -> bool:
    conn = sqlite3.connect(CFG.db_path)
    try:
        cur = conn.execute("DELETE FROM stopwords WHERE chat_id = ? AND word = ?", (chat_id, word))
        conn.commit()
        return cur.rowcount > 0
    finally:
        conn.close()


async def db_del_stopword(chat_id: int, word: str) -> bool:
    async with _db_lock:
        removed = await asyncio.to_thread(_del_stopword_sync, chat_id, word)
    _stopwords_cache.pop(chat_id, None)
    return removed


def _get_db_stats_sync() -> Tuple[int, int, int, int]:
    conn = sqlite3.connect(CFG.db_path)
    try:
        warns_count = conn.execute("SELECT COUNT(*) FROM warns WHERE count > 0").fetchone()[0]
        bans_count = conn.execute("SELECT COUNT(*) FROM bans").fetchone()[0]
        users_count = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    finally:
        conn.close()
    size_bytes = os.path.getsize(CFG.db_path) if os.path.exists(CFG.db_path) else 0
    return warns_count, bans_count, users_count, size_bytes


async def db_get_stats() -> Tuple[int, int, int, int]:
    async with _db_lock:
        return await asyncio.to_thread(_get_db_stats_sync)
# ... existing code ...
def _validate_and_restore_sync(tmp_path: str) -> Tuple[int, int, int]:
    conn = sqlite3.connect(tmp_path)
    try:
        integrity = conn.execute("PRAGMA integrity_check").fetchone()
        if not integrity or integrity[0].lower() != "ok":
            raise ValueError("Файл базы данных повреждён")
        tables = {row[0] for row in conn.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
        if not (tables & {"warns", "bans", "users", "whitelist", "stopwords"}):
            raise ValueError("В файле нет таблиц бота")
        _create_tables_on_conn(conn)
        conn.commit()
        warns_count = conn.execute("SELECT COUNT(*) FROM warns WHERE count > 0").fetchone()[0]
        bans_count = conn.execute("SELECT COUNT(*) FROM bans").fetchone()[0]
        users_count = conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    finally:
        conn.close()

    if os.path.exists(CFG.db_path):
        shutil.copy2(CFG.db_path, f"{CFG.db_path}.prev.bak")

    shutil.copy2(tmp_path, CFG.db_path)
    for suffix in ("-wal", "-shm"):
        sidecar = f"{CFG.db_path}{suffix}"
        if os.path.exists(sidecar):
            try:
                os.remove(sidecar)
            except OSError:
                pass
    return warns_count, bans_count, users_count


async def db_restore_from_file(tmp_path: str) -> Tuple[int, int, int]:
    async with _db_lock:
        result = await asyncio.to_thread(_validate_and_restore_sync, tmp_path)
    _whitelist_cache.clear()
    _stopwords_cache.clear()
    return result
# ... existing code ...
    try:
        await db_create_backup_file(tmp_path)
        warns_count, bans_count, users_count, size_bytes = await db_get_stats()
        size_kb = max(1, round(size_bytes / 1024))
        header = "🗄 <b>Автобэкап базы данных (раз в 24ч)</b>" if is_auto else "📦 <b>Резервная копия базы данных</b>"
        caption = (
            f"{header}\n"
            f"📅 Дата: {datetime.now().strftime('%d.%m.%Y %H:%M')}\n"
            f"👥 Пользователей: {users_count}\n"
            f"⚠️ Активных варнов: {warns_count}\n"
            f"🚫 Записей о банах: {bans_count}\n"
            f"💾 Размер: ~{size_kb} КБ"
        )
        doc = FSInputFile(tmp_path, filename=f"adonis_backup_{timestamp}.db")
# ... existing code ...
def _extract_command_args(message: Message) -> str:
    text = (message.text or "").strip()
    parts = text.split(maxsplit=1)
    return parts[1].strip() if len(parts) > 1 else ""


def _normalize_url_entry(raw: str) -> str:
    value = raw.strip().strip("<>\"'()[]{}.,!?;:»«")
    if not value:
        return ""
    if value.startswith("@"):
        return f"t.me/{value[1:].lower()}"
    value = re.sub(r"^https?://", "", value, flags=re.IGNORECASE)
    value = re.sub(r"^www\.", "", value, flags=re.IGNORECASE)
    value = value.rstrip("/")
    return value.lower()


def _extract_urls_and_mentions(message: Message, text: str) -> Tuple[List[str], bool]:
    urls: List[str] = list(LINK_PATTERN.findall(text))
    has_mention = bool(MENTION_PATTERN.search(text))
    for ent in message.entities or []:
        if ent.type == MessageEntityType.TEXT_LINK and ent.url:
            urls.append(ent.url)
        elif ent.type == MessageEntityType.URL and message.text:
            urls.append(ent.extract_from(message.text))
        elif ent.type in {MessageEntityType.MENTION, MessageEntityType.TEXT_MENTION}:
            has_mention = True
    for ent in message.caption_entities or []:
        if ent.type == MessageEntityType.TEXT_LINK and ent.url:
            urls.append(ent.url)
        elif ent.type == MessageEntityType.URL and message.caption:
            urls.append(ent.extract_from(message.caption))
        elif ent.type in {MessageEntityType.MENTION, MessageEntityType.TEXT_MENTION}:
            has_mention = True
    return urls, has_mention


def _is_url_allowed(raw_url: str, chat, whitelist: Set[str]) -> bool:
    norm = _normalize_url_entry(raw_url)
    if not norm:
        return True
    norm_no_query = norm.split("?", 1)[0].split("#", 1)[0].rstrip("/")
    host = norm_no_query.split("/", 1)[0]

    chat_username = getattr(chat, "username", None)
    if chat_username:
        uname = chat_username.lower()
        for prefix in (f"t.me/{uname}", f"telegram.me/{uname}"):
            if norm_no_query == prefix or norm_no_query.startswith(prefix + "/"):
                return True

    raw_chat_id = str(chat.id)
    clean_chat_id = raw_chat_id[4:] if raw_chat_id.startswith("-100") else raw_chat_id.lstrip("-")
    for prefix in (f"t.me/c/{clean_chat_id}", f"telegram.me/c/{clean_chat_id}"):
        if norm_no_query == prefix or norm_no_query.startswith(prefix + "/"):
            return True

    for entry in whitelist:
        if "/" in entry:
            variants = [entry]
            if entry.startswith("t.me/"):
                variants.append("telegram.me/" + entry[5:])
            for variant in variants:
                if norm_no_query == variant or norm_no_query.startswith(variant + "/"):
                    return True
        else:
            if host == entry or host.endswith("." + entry):
                return True
    return False


def _is_channel_allowed(channel_chat, whitelist: Set[str]) -> bool:
    if not channel_chat:
        return False
    if str(channel_chat.id) in whitelist:
        return True
    uname = getattr(channel_chat, "username", None)
    if uname:
        u = uname.lower()
        if f"t.me/{u}" in whitelist or f"telegram.me/{u}" in whitelist:
            return True
    return False


def _matches_stopword(text: str, stopwords: Set[str]) -> Optional[str]:
    if not text or not stopwords:
        return None
    for word in stopwords:
        if not word:
            continue
        escaped = re.escape(word)
        prefix = r"\b" if word[0].isalnum() else ""
        suffix = r"\b" if word[-1].isalnum() else ""
        if re.search(f"{prefix}{escaped}{suffix}", text, re.IGNORECASE):
            return word
    return None


def _detect_spam(
    message: Message,
    whitelist: Set[str],
    stopwords: Set[str],
) -> Tuple[Optional[str], Optional[str]]:
    text = message.text or message.caption or ""

    forward_origin = getattr(message, "forward_origin", None)
    fwd_channel = None
    if MessageOriginChannel is not None and isinstance(forward_origin, MessageOriginChannel):
        fwd_channel = forward_origin.chat
    elif message.forward_from_chat is not None and message.forward_from_chat.type == ChatType.CHANNEL:
        fwd_channel = message.forward_from_chat

    if fwd_channel is not None and not getattr(message, "is_automatic_forward", False):
        if not _is_channel_allowed(fwd_channel, whitelist):
            return "ban", "Пересылка сообщений из каналов запрещена!"

    urls, has_mention = _extract_urls_and_mentions(message, text)
    if urls:
        for url in urls:
            if not _is_url_allowed(url, message.chat, whitelist):
                return "ban", "Ссылки и реклама запрещены!"

    if not text:
        return None, None

    matched_stopword = _matches_stopword(text, stopwords)
    if matched_stopword:
        return "warn", "Использование запрещённого слова"

    contact_hits = (1 if has_mention else 0) + sum(1 for p in _CONTACT_PATTERNS if p.search(text))
    offer_hits = sum(1 for p in _OFFER_PATTERNS if p.search(text))
    scam_hits = sum(1 for p in _JOB_SCAM_PATTERNS if p.search(text))

    if (scam_hits >= 2 and contact_hits >= 1) or scam_hits >= 3:
        return "warn", "Похоже на рекламу «лёгкого заработка»"

    if contact_hits >= 1 and offer_hits >= 1:
        return "warn", "Похоже на коммерческую рекламу или объявление"

    return None, None
# ... existing code ...
def schedule_delete(message: Optional[Message], delay: int = 15) -> None:
    if not message:
        return

    async def _delete() -> None:
        await asyncio.sleep(delay)
        try:
            await message.delete()
        except Exception:
            pass

    task = asyncio.create_task(_delete())
    _bg_tasks.add(task)
    task.add_done_callback(_bg_tasks.discard)


async def _get_unmute_permissions(chat_id: int) -> ChatPermissions:
    try:
        chat_info = await bot.get_chat(chat_id)
        if chat_info.permissions and chat_info.permissions.can_send_messages is not False:
            return chat_info.permissions
    except Exception:
        pass
    try:
        return ChatPermissions(
            can_send_messages=True,
            can_send_audios=True,
            can_send_documents=True,
            can_send_photos=True,
            can_send_videos=True,
            can_send_video_notes=True,
            can_send_voice_notes=True,
            can_send_polls=True,
            can_send_other_messages=True,
            can_add_web_page_previews=True,
        )
    except TypeError:
        return ChatPermissions(
            can_send_messages=True,
            can_send_media_messages=True,
            can_send_polls=True,
            can_send_other_messages=True,
            can_add_web_page_previews=True,
        )


async def _sync_chat_admins(chat_id: int) -> None:
    if chat_id in _synced_chats:
        return
    _synced_chats.add(chat_id)
    try:
        admins = await bot.get_chat_administrators(chat_id)
        for admin in admins:
            if not admin.user.is_bot:
                await db_upsert_user(chat_id, admin.user, msg_inc=0, words_inc=0)
    except Exception as e:
        logger.warning(f"Failed to sync chat admins for {chat_id}: {e}")
# ... existing code ...
    if not await is_bot_admin(message.chat.id):
        await message.answer("❌ Бот не является администратором!")
        return
    try:
        permissions = await _get_unmute_permissions(message.chat.id)
        await _throttled_moderation_call(
            lambda: bot.restrict_chat_member(chat_id=message.chat.id, user_id=target.id, permissions=permissions)
        )
        try:
            await message.delete()
        except Exception:
            pass
        msg = await message.answer(f"🔊 {target.mention_html()} снова может писать!", parse_mode=ParseMode.HTML)
        schedule_delete(msg, 15)
    except Exception as e:
        logger.error(f"Unmute command failed: {e}")
        await message.answer(f"❌ Ошибка снятия мута: {e}")
# ... existing code ...
        await message.answer(report_text, parse_mode=ParseMode.HTML)
    except Exception as e:
        logger.error(f"Report command failed: {e}")


async def _do_info(message: Message) -> None:
    target = (
        message.reply_to_message.from_user
        if message.reply_to_message and message.reply_to_message.from_user
        else message.from_user
    )
    if not target:
        return
    await db_upsert_user(message.chat.id, target, msg_inc=0, words_inc=0)
    profile = await db_get_user_profile(message.chat.id, target.id)

    role_label = "👤 Участник"
    try:
        member = await bot.get_chat_member(chat_id=message.chat.id, user_id=target.id)
        role_map = {
            "creator": "👑 Владелец чата",
            "administrator": "🛡 Администратор",
            "member": "👤 Участник",
            "restricted": "🔇 Ограничен",
            "left": "🚪 Покинул чат",
            "kicked": "🚫 Забанен",
        }
        role_label = role_map.get(member.status, "👤 Участник")
    except Exception:
        pass

    username = target.username or profile.get("username")
    username_str = f"@{html.escape(username)}" if username else "отсутствует"
    first_seen = profile.get("first_seen") or "неизвестно"
    bans_str = f"{profile['chat_bans']}"
    if profile["total_bans"] > profile["chat_bans"]:
        bans_str += f" (всего: {profile['total_bans']})"

    text = (
        f"👤 <b>Профиль участника</b>\n\n"
        f"• Имя: {target.mention_html()}\n"
        f"• Юзернейм: {username_str}\n"
        f"• ID: <code>{target.id}</code>\n"
        f"• Статус: {role_label}\n\n"
        f"📊 <b>Активность в чате:</b>\n"
        f"• Сообщений: <b>{profile['messages_count']}</b>\n"
        f"• Написано слов: <b>{profile['words_count']}</b>\n"
        f"• Варны: <b>{profile['warns']}/{CFG.max_warns}</b>\n"
        f"• Банов: <b>{bans_str}</b>\n"
        f"• В базе с: <code>{html.escape(str(first_seen))}</code>"
    )
    await send_safe_message(message, text, parse_mode=ParseMode.HTML)


class UserTrackingMiddleware(BaseMiddleware):
    async def __call__(
        self,
        handler: Callable[[Message, Dict[str, Any]], Awaitable[Any]],
        event: Message,
        data: Dict[str, Any],
    ) -> Any:
        if (
            event.chat.type in {ChatType.GROUP, ChatType.SUPERGROUP}
            and event.from_user
            and not event.from_user.is_bot
        ):
            if event.chat.id not in _synced_chats:
                task = asyncio.create_task(_sync_chat_admins(event.chat.id))
                _bg_tasks.add(task)
                task.add_done_callback(_bg_tasks.discard)

            if not event.new_chat_members and not event.left_chat_member:
                raw_text = (event.text or event.caption or "").strip()
                is_cmd = raw_text.startswith("/")
                msg_inc = 0 if is_cmd else 1
                words_inc = 0 if is_cmd else len(_WORD_TOKEN_PATTERN.findall(raw_text))
                await db_upsert_user(event.chat.id, event.from_user, msg_inc=msg_inc, words_inc=words_inc)
        return await handler(event, data)


class AntiFloodMiddleware(BaseMiddleware):
# ... existing code ...
        "<b>Модерация (админы, работают и со слэшем, и словом в ответ):</b>\n"
        "/ban или <code>бан [причина]</code> — забанить\n"
        "/unban или <code>разбан [ID]</code> — разбанить\n"
        "/kick или <code>кик [причина]</code> — кикнуть\n"
        "/mute или <code>мут [30м/2ч/1д] [причина]</code> — заглушить\n"
        "/unmute или <code>размут</code> — снять мут\n"
        "/warn или <code>варн [причина]</code> — предупреждение (3 = бан)\n"
        "/unwarn или <code>анварн [все]</code> — снять предупреждение\n"
        "/bans — последние 10 банов\n\n"
        "<b>Фильтры чата (админы):</b>\n"
        "/allow &lt;домен/@канал&gt; — добавить в белый список ссылок\n"
        "/disallow &lt;домен/@канал&gt; — убрать из белого списка\n"
        "/whitelist — список разрешённых ссылок\n"
        "/addword &lt;слово/фраза&gt; — добавить стоп-слово (удаление + варн)\n"
        "/delword &lt;слово/фраза&gt; — удалить стоп-слово\n"
        "/words — список стоп-слов чата\n\n"
        "<b>Для всех:</b>\n"
        "/info или <code>инфо</code> / <code>профиль</code> — статистика участника\n"
        "/report или <code>репорт</code> / <code>жалоба</code> — позвать админов"
        f"{owner_block}",
        parse_mode=ParseMode.HTML,
    )


@dp.message(Command("db"), F.chat.type == ChatType.PRIVATE)
async def cmd_db_panel(message: Message) -> None:
    if not message.from_user or message.from_user.id != CFG.admin_id:
        await message.answer("❌ Команда доступна только владельцу бота.")
        return
    warns_count, bans_count, users_count, size_bytes = await db_get_stats()
    size_kb = max(1, round(size_bytes / 1024))
    text = (
        f"🗄 <b>Управление базой данных</b>\n\n"
        f"👥 Пользователей в БД: <b>{users_count}</b>\n"
        f"⚠️ Активных варнов: <b>{warns_count}</b>\n"
        f"🚫 Записей о банах: <b>{bans_count}</b>\n"
        f"💾 Размер файла: <b>~{size_kb} КБ</b>\n"
        f"🕒 Автобэкап: каждые {round(CFG.backup_interval_seconds / 3600)} ч."
    )
    await message.answer(text, parse_mode=ParseMode.HTML, reply_markup=_db_panel_keyboard())
# ... existing code ...
    try:
        await bot.download(doc, destination=tmp_path)
        warns_count, bans_count, users_count = await db_restore_from_file(tmp_path)
        _awaiting_db_restore = False
        await message.answer(
            f"✅ <b>База данных успешно восстановлена!</b>\n\n"
            f"👥 Загружено пользователей: <b>{users_count}</b>\n"
            f"⚠️ Загружено активных варнов: <b>{warns_count}</b>\n"
            f"🚫 Загружено записей о банах: <b>{bans_count}</b>",
            parse_mode=ParseMode.HTML,
            reply_markup=_db_panel_keyboard(),
        )
    except Exception as e:
# ... existing code ...
async def _captcha_timeout(chat_id: int, user_id: int, msg_id: int) -> None:
    key = (chat_id, user_id)
    try:
        await asyncio.sleep(CFG.captcha_timeout_seconds)
        if key not in _pending_captchas:
            return
        _pending_captchas.pop(key, None)
        try:
            await bot.delete_message(chat_id=chat_id, message_id=msg_id)
        except Exception:
            pass
        if await is_bot_admin(chat_id):
            await _throttled_moderation_call(
                lambda: bot.ban_chat_member(chat_id=chat_id, user_id=user_id)
            )
            await bot.unban_chat_member(chat_id=chat_id, user_id=user_id)
    except asyncio.CancelledError:
        pass
    except Exception as e:
        logger.warning(f"Captcha timeout kick failed for {user_id} in {chat_id}: {e}")


@dp.callback_query(F.data.startswith("captcha:"))
async def cb_captcha(callback: CallbackQuery) -> None:
    parts = (callback.data or "").split(":")
    if len(parts) != 3:
        await callback.answer()
        return
    try:
        chat_id = int(parts[1])
        target_user_id = int(parts[2])
    except ValueError:
        await callback.answer()
        return

    if not callback.from_user or callback.from_user.id != target_user_id:
        await callback.answer("❌ Эта проверка предназначена не для тебя!", show_alert=True)
        return

    key = (chat_id, target_user_id)
    pending = _pending_captchas.pop(key, None)
    if pending:
        pending[0].cancel()

    try:
        permissions = await _get_unmute_permissions(chat_id)
        await _throttled_moderation_call(
            lambda: bot.restrict_chat_member(chat_id=chat_id, user_id=target_user_id, permissions=permissions)
        )
    except Exception as e:
        logger.warning(f"Captcha unmute failed: {e}")

    await callback.answer("✅ Проверка пройдена! Добро пожаловать.")
    if callback.message:
        try:
            await callback.message.edit_text(
                f"👋 Добро пожаловать, {callback.from_user.mention_html()}!\nСоблюдай правила чата. Спам и ссылки запрещены.",
                parse_mode=ParseMode.HTML,
            )
            schedule_delete(callback.message, 20)
        except Exception:
            pass


@dp.message(F.new_chat_members)
async def welcome_and_clean_join(message: Message) -> None:
    try:
        await message.delete()
    except Exception:
        pass
    bot_can_mod = await is_bot_admin(message.chat.id)
    for member in message.new_chat_members:
        if member.is_bot:
            continue
        await db_upsert_user(message.chat.id, member, msg_inc=0, words_inc=0)
        if bot_can_mod:
            key = (message.chat.id, member.id)
            old_pending = _pending_captchas.pop(key, None)
            if old_pending:
                old_pending[0].cancel()
            try:
                await _throttled_moderation_call(
                    lambda m=member: bot.restrict_chat_member(
                        chat_id=message.chat.id,
                        user_id=m.id,
                        permissions=ChatPermissions(can_send_messages=False),
                    )
                )
                kb = InlineKeyboardMarkup(
                    inline_keyboard=[
                        [
                            InlineKeyboardButton(
                                text="✅ Я человек",
                                callback_data=f"captcha:{message.chat.id}:{member.id}",
                            )
                        ]
                    ]
                )
                timeout_min = max(1, round(CFG.captcha_timeout_seconds / 60))
                captcha_msg = await message.answer(
                    f"👋 Привет, {member.mention_html()}!\n"
                    f"Нажми кнопку ниже в течение {timeout_min} мин., чтобы подтвердить, что ты не бот.",
                    parse_mode=ParseMode.HTML,
                    reply_markup=kb,
                )
                task = asyncio.create_task(_captcha_timeout(message.chat.id, member.id, captcha_msg.message_id))
                _pending_captchas[key] = (task, captcha_msg.message_id)
                continue
            except Exception as e:
                logger.warning(f"Captcha setup failed: {e}")

        welcome_text = f"👋 Добро пожаловать, {member.mention_html()}!\nСоблюдай правила чата. Спам и ссылки запрещены."
        msg = await message.answer(welcome_text, parse_mode=ParseMode.HTML)
        schedule_delete(msg, 30)


@dp.message(F.left_chat_member)
async def clean_leave(message: Message) -> None:
    if message.left_chat_member:
        key = (message.chat.id, message.left_chat_member.id)
        pending = _pending_captchas.pop(key, None)
        if pending:
            pending[0].cancel()
            try:
                await bot.delete_message(chat_id=message.chat.id, message_id=pending[1])
            except Exception:
                pass
    try:
        await message.delete()
    except Exception:
        pass
# ... existing code ...
@dp.message(Command("report"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_report(message: Message) -> None:
    await _do_report(message)


@dp.message(Command("info"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_info(message: Message) -> None:
    await _do_info(message)


@dp.message(Command("allow"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_allow_link(message: Message) -> None:
    if not await is_admin(message):
        await message.answer("❌ Только для администраторов.")
        return
    raw = _extract_command_args(message)
    entry = _normalize_url_entry(raw)
    if not entry:
        await message.answer("⚠️ Укажите домен, ссылку или @канал: <code>/allow youtube.com</code>", parse_mode=ParseMode.HTML)
        return
    added = await db_add_whitelist(message.chat.id, entry)
    if added:
        await message.answer(f"✅ Добавлено в белый список чата: <code>{html.escape(entry)}</code>", parse_mode=ParseMode.HTML)
    else:
        await message.answer(f"ℹ️ Уже в белом списке: <code>{html.escape(entry)}</code>", parse_mode=ParseMode.HTML)


@dp.message(Command("disallow"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_disallow_link(message: Message) -> None:
    if not await is_admin(message):
        await message.answer("❌ Только для администраторов.")
        return
    raw = _extract_command_args(message)
    entry = _normalize_url_entry(raw)
    if not entry:
        await message.answer("⚠️ Укажите запись для удаления: <code>/disallow youtube.com</code>", parse_mode=ParseMode.HTML)
        return
    removed = await db_del_whitelist(message.chat.id, entry)
    if removed:
        await message.answer(f"🗑 Удалено из белого списка: <code>{html.escape(entry)}</code>", parse_mode=ParseMode.HTML)
    else:
        await message.answer(f"ℹ️ Запись не найдена в белом списке: <code>{html.escape(entry)}</code>", parse_mode=ParseMode.HTML)


@dp.message(Command("whitelist"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_show_whitelist(message: Message) -> None:
    if not await is_admin(message):
        await message.answer("❌ Только для администраторов.")
        return
    entries = sorted(await db_get_whitelist(message.chat.id))
    if not entries:
        await message.answer(
            "📋 Белый список пуст.\n<i>Ссылки на сообщения этого же чата разрешены автоматически.</i>",
            parse_mode=ParseMode.HTML,
        )
        return
    lines = ["📋 <b>Белый список ссылок и каналов:</b>\n"]
    lines.extend(f"• <code>{html.escape(e)}</code>" for e in entries)
    lines.append("\n<i>Ссылки на этот чат также разрешены автоматически.</i>")
    await send_safe_message(message, "\n".join(lines), parse_mode=ParseMode.HTML)


@dp.message(Command("addword"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_add_stopword(message: Message) -> None:
    if not await is_admin(message):
        await message.answer("❌ Только для администраторов.")
        return
    word = _extract_command_args(message).strip().lower()
    if not word:
        await message.answer("⚠️ Укажите слово или фразу: <code>/addword казино</code>", parse_mode=ParseMode.HTML)
        return
    added = await db_add_stopword(message.chat.id, word)
    if added:
        await message.answer(f"✅ Стоп-слово добавлено: <code>{html.escape(word)}</code>", parse_mode=ParseMode.HTML)
    else:
        await message.answer(f"ℹ️ Это стоп-слово уже есть в списке: <code>{html.escape(word)}</code>", parse_mode=ParseMode.HTML)


@dp.message(Command("delword"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_del_stopword(message: Message) -> None:
    if not await is_admin(message):
        await message.answer("❌ Только для администраторов.")
        return
    word = _extract_command_args(message).strip().lower()
    if not word:
        await message.answer("⚠️ Укажите слово для удаления: <code>/delword казино</code>", parse_mode=ParseMode.HTML)
        return
    removed = await db_del_stopword(message.chat.id, word)
    if removed:
        await message.answer(f"🗑 Стоп-слово удалено: <code>{html.escape(word)}</code>", parse_mode=ParseMode.HTML)
    else:
        await message.answer(f"ℹ️ Стоп-слово не найдено: <code>{html.escape(word)}</code>", parse_mode=ParseMode.HTML)


@dp.message(Command("words"), F.chat.type.in_({ChatType.GROUP, ChatType.SUPERGROUP}))
async def cmd_show_stopwords(message: Message) -> None:
    if not await is_admin(message):
        await message.answer("❌ Только для администраторов.")
        return
    words = sorted(await db_get_stopwords(message.chat.id))
    if not words:
        await message.answer("📋 Список стоп-слов для этого чата пуст.")
        return
    lines = ["📋 <b>Стоп-слова чата (удаление + варн):</b>\n"]
    lines.extend(f"• <code>{html.escape(w)}</code>" for w in words)
    await send_safe_message(message, "\n".join(lines), parse_mode=ParseMode.HTML)
# ... existing code ...
    cmd = match.group(1).lower()
    args = (match.group(2) or "").strip()

    if cmd in {"инфо", "профиль", "стата", "info"}:
        if not args:
            await _do_info(message)
            return True
        return False

    if cmd in {"репорт", "жалоба"}:
# ... existing code ...
    text_content = message.text or message.caption or ""
    if text_content.startswith("/"):
        return

    whitelist = await db_get_whitelist(message.chat.id)
    stopwords = await db_get_stopwords(message.chat.id)

    if message.sender_chat and message.sender_chat.type == ChatType.CHANNEL:
        action, reason = _detect_spam(message, whitelist, stopwords)
        if action and reason:
            try:
                await message.delete()
                if action == "ban":
                    await _throttled_moderation_call(
                        lambda: bot.ban_chat_sender_chat(chat_id=message.chat.id, sender_chat_id=message.sender_chat.id)
                    )
                    channel_name = html.escape(message.sender_chat.title or "Канал")
                    warn_msg = await message.answer(
                        f"🚫 Канал <b>{channel_name}</b> заблокирован.\nПричина: {html.escape(reason)}",
                        parse_mode=ParseMode.HTML,
                    )
                    schedule_delete(warn_msg, 15)
            except Exception as e:
                logger.error(f"Channel moderation failed: {e}")
        return

    if not message.from_user:
        return

    user_is_admin = await is_admin(message)
    if user_is_admin is None:
        logger.warning("Admin check failed; skipping auto-moderation for this message")
        return
    if user_is_admin:
        return

    action, reason = _detect_spam(message, whitelist, stopwords)
    if not action or not reason:
        return
# ... existing code ...
async def main() -> None:
    global bot_id, bot_username
    await init_db()
    dp.message.outer_middleware(UserTrackingMiddleware())
    dp.message.middleware(AntiFloodMiddleware(dm_limit=CFG.dm_flood_seconds, group_limit=CFG.group_flood_seconds))
    backup_task = asyncio.create_task(periodic_backup_loop())
# ... existing code ...
    finally:
        backup_task.cancel()
        for task, _ in list(_pending_captchas.values()):
            task.cancel()
        _pending_captchas.clear()
        try:
            await backup_task
        except asyncio.CancelledError:
            pass
        await bot.session.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except (KeyboardInterrupt, SystemExit):
        logger.info("Shutting down.")