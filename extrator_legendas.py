#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Aplicação Desktop (GUI Tkinter) para Extrair Legendas Embebidas de Ficheiros de Vídeo para formato .SRT
e Traduzir Automaticamente para Português Europeu (PT-PT) mantendo:
  - Os tempos (timestamps) exatos da legenda original
  - Texto limpo sem tags HTML nem códigos de formatação ASS/SSA
  - Conversão automática de medidas imperiais (pés, polegadas, jardas, milhas, libras, °F) para sistema métrico (metros, cm, km, kg, °C)
  - Preservação de nomes próprios e locais (ex.: Oak Island, Money Pit, Garden Shaft, nomes de pessoas)
"""

import os
import re
import sys
import html
import json
import time
import shutil
import threading
import subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, scrolledtext

import requests

try:
    import imageio_ffmpeg
except ImportError:
    imageio_ffmpeg = None


# Mapeamento de códigos de idioma ISO 639-1 / 639-2 comuns
LANGUAGE_ALIASES = {
    "pt": {"pt", "por", "pt-pt", "pt-br", "portuguese", "português", "portugues", "pob"},
    "en": {"en", "eng", "en-us", "en-gb", "english", "inglês", "ingles"},
    "es": {"es", "spa", "es-es", "es-la", "spanish", "espanhol", "español"},
    "fr": {"fr", "fre", "fra", "french", "francês", "frances"},
    "de": {"de", "ger", "deu", "german", "alemão", "alemao"},
    "it": {"it", "ita", "italian", "italiano"},
}

LANGUAGE_LABELS = {
    "pt": "Português (pt/por)",
    "en": "Inglês (en/eng)",
    "es": "Espanhol (es/spa)",
    "fr": "Francês (fr/fre)",
}

IMAGE_SUBTITLE_CODECS = {
    "hdmv_pgs_subtitle", "pgssub", "dvd_subtitle", "dvdsub", "dvb_subtitle", "xsub"
}

VIDEO_EXTENSIONS = (".mkv", ".mp4", ".avi", ".mov", ".webm", ".m4v", ".ts", ".m2ts", ".wmv", ".flv")

# Glossário predefinido de nomes próprios e locais que nunca devem ser traduzidos
DEFAULT_PROPER_NOUNS = [
    "Oak Island",
    "Money Pit",
    "Garden Shaft",
    "Smith's Cove",
    "Nolan's Cross",
    "Baby Blob",
    "Golden Egg",
    "Aladdin's Cave",
    "Solution Channel",
    "Shaft Six",
    "Shaft 6",
    "Shaft 2",
    "Shaft 9",
    "Sempre Avanti",
    "Rick Lagina",
    "Marty Lagina",
    "Craig Tester",
    "Gary Drayton",
    "Jack Begley",
    "Alex Lagina",
    "Peter Fornetti",
    "Charles Barkhouse",
    "Terry Matheson",
    "Ian Spooner",
    "Billy Gerhardt",
    "Laird Niven",
    "Emma Culligan",
    "Scott Barlow",
    "Steve Guptill",
    "Doug Crowell",
    "Pete Kelsey",
    "William Phips",
    "Fred Nolan",
    "Dan Blankenship",
    "Dave Blankenship",
    "Zena Halpern",
    "Carmen Legge",
    "Corjan Mol",
    "Rick",
    "Marty",
    "Craig",
    "Tester",
    "Gary",
    "Drayton",
    "Begley",
    "Barkhouse",
    "Matheson",
    "Spooner",
    "Gerhardt",
    "Niven",
    "Culligan",
    "Guptill",
    "Crowell",
    "Kelsey",
    "Lagina",
    "Phips",
    "Fiona",
    "Dumas",
    "SLAM",
]

# Números por extenso em inglês para conversão de unidades
ENGLISH_WORD_NUMBERS = {
    "a": 1,
    "an": 1,
    "one": 1,
    "two": 2,
    "three": 3,
    "four": 4,
    "five": 5,
    "six": 6,
    "seven": 7,
    "eight": 8,
    "nine": 9,
    "ten": 10,
    "eleven": 11,
    "twelve": 12,
    "thirteen": 13,
    "fourteen": 14,
    "fifteen": 15,
    "sixteen": 16,
    "seventeen": 17,
    "eighteen": 18,
    "nineteen": 19,
    "twenty": 20,
    "twenty-five": 25,
    "thirty": 30,
    "forty": 40,
    "fifty": 50,
    "sixty": 60,
    "seventy": 70,
    "eighty": 80,
    "ninety": 90,
    "hundred": 100,
    "a hundred": 100,
    "one hundred": 100,
    "two hundred": 200,
    "three hundred": 300,
    "four hundred": 400,
    "five hundred": 500,
    "half": 0.5,
    "half a": 0.5,
}


def parse_en_number(val_str: str) -> float | None:
    """Converte uma string numérica ou palavra em inglês ('137', '40,000', 'ten', 'seven') para float."""
    s = val_str.strip().lower()
    if s in ENGLISH_WORD_NUMBERS:
        return float(ENGLISH_WORD_NUMBERS[s])
    s_clean = s.replace(",", "")
    try:
        return float(s_clean)
    except ValueError:
        return None


def format_pt_int_or_dec(value: float) -> str:
    """Formata um número de forma natural para PT-PT (arredondado a inteiro na maioria dos casos)."""
    rounded = round(value)
    if rounded == 0 and value > 0:
        return f"{value:.1f}".replace(".", ",")
    if abs(value - rounded) >= 0.35 and value < 5:
        half = round(value * 2) / 2
        if half != int(half):
            return f"{half:.1f}".replace(".", ",")
    if rounded >= 10000:
        return f"{rounded:,}".replace(",", ".")
    return str(int(rounded))


def feet_to_metric_val(ft: float) -> tuple[str, str]:
    """Devolve (valor_formatado, unidade_en) para pés -> metros ou cm."""
    meters = ft * 0.3048
    if meters < 0.9:
        cm = round(ft * 30.48 / 5) * 5 or round(ft * 30.48)
        return str(int(cm)), "cm"
    m_round = round(meters)
    if m_round <= 1:
        return "1", "meter"
    return str(int(m_round)), "meters"


def convert_imperial_to_metric_en(text: str) -> str:
    """
    Converte medidas imperiais (feet/foot/ft, inches/inch, yards/yard, miles/mile, pounds/lbs, °F)
    no texto em inglês para o equivalente métrico ANTES da tradução contextual.
    Assim o tradutor já constrói a frase em Português Europeu com as unidades métricas corretas.
    """
    # 1. Expressões idiomáticas de medidas aproximadas
    idioms = [
        (r"\ba\s+few\s+feet\b", "a few meters"),
        (r"\ba\s+couple\s+(?:of\s+)?feet\b", "two meters"),
        (r"\bhundreds\s+of\s+feet\b", "hundreds of meters"),
        (r"\bthousands\s+of\s+feet\b", "thousands of meters"),
        (r"\bseveral\s+hundred\s+yards\b", "several hundred meters"),
        (r"\bhundreds\s+of\s+yards\b", "hundreds of meters"),
        (r"\ba\s+few\s+yards\b", "a few meters"),
        (r"\ba\s+few\s+inches\b", "a few centimeters"),
        (r"\ba\s+couple\s+(?:of\s+)?inches\b", "a few centimeters"),
        (r"\binch\s+by\s+inch\b", "centimeter by centimeter"),
        (r"\bfoot\s+by\s+foot\b", "meter by meter"),
        (r"\bhalf\s+a\s+mile\b", "800 meters"),
        (r"\ba\s+quarter\s+(?:of\s+a\s+)?mile\b", "400 meters"),
    ]
    for pat, repl in idioms:
        text = re.sub(pat, repl, text, flags=re.IGNORECASE)

    num_words = "|".join(sorted((re.escape(k) for k in ENGLISH_WORD_NUMBERS.keys()), key=len, reverse=True))
    num_pat = rf"(?:\d[\d,]*(?:\.\d+)?|{num_words})"

    # 2. Intervalos: "between X and Y feet/inches/yards/miles" ou "X to/or Y feet/inches/yards"
    range_re = re.compile(
        rf"\b(?P<prep>between\s+)?(?P<n1>{num_pat})\s+(?P<conj>and|or|to)\s+(?P<n2>{num_pat})\s*(?P<unit>feet|foot|ft\.?|inches|inch|yards|yard|miles|mile)\b",
        flags=re.IGNORECASE,
    )

    def _replace_range(m: re.Match) -> str:
        prep = m.group("prep") or ""
        conj = m.group("conj")
        v1 = parse_en_number(m.group("n1"))
        v2 = parse_en_number(m.group("n2"))
        unit = m.group("unit").lower().rstrip(".")
        if v1 is None or v2 is None:
            return m.group(0)

        if unit in ("feet", "foot", "ft"):
            m1 = max(1, round(v1 * 0.3048))
            m2 = max(1, round(v2 * 0.3048))
            if m1 == m2:
                m2 = m1 + 1
            return f"{prep}{m1} {conj} {m2} meters"
        if unit in ("inches", "inch"):
            c1 = max(1, round(v1 * 2.54))
            c2 = max(1, round(v2 * 2.54))
            return f"{prep}{c1} {conj} {c2} cm"
        if unit in ("yards", "yard"):
            y1 = max(1, round(v1 * 0.9144))
            y2 = max(1, round(v2 * 0.9144))
            return f"{prep}{y1} {conj} {y2} meters"
        if unit in ("miles", "mile"):
            k1 = max(1, round(v1 * 1.60934))
            k2 = max(1, round(v2 * 1.60934))
            return f"{prep}{k1} {conj} {k2} km"
        return m.group(0)

    text = range_re.sub(_replace_range, text)

    # 3. Medidas compostas com hífen: ex. "seven-foot-diameter", "90-foot", "40,000-pound", "six-inch"
    hyphen_re = re.compile(
        rf"\b(?P<n>{num_pat})-(?P<unit>foot|feet|inch|yard|mile|pound|lb)(?:-(?P<suffix>[a-zA-Z]+))?\b",
        flags=re.IGNORECASE,
    )

    def _replace_hyphen(m: re.Match) -> str:
        val = parse_en_number(m.group("n"))
        unit = m.group("unit").lower()
        suffix = m.group("suffix")
        if val is None:
            return m.group(0)

        if unit in ("foot", "feet"):
            v_str, u_str = feet_to_metric_val(val)
            u_sing = "meter" if u_str.startswith("meter") else "cm"
            return f"{v_str}-{u_sing}-{suffix}" if suffix else f"{v_str}-{u_sing}"
        if unit == "inch":
            cm = max(1, round(val * 2.54))
            return f"{cm}-cm-{suffix}" if suffix else f"{cm}-cm"
        if unit == "yard":
            mt = max(1, round(val * 0.9144))
            return f"{mt}-meter-{suffix}" if suffix else f"{mt}-meter"
        if unit == "mile":
            km = max(1, round(val * 1.60934))
            return f"{km}-km-{suffix}" if suffix else f"{km}-km"
        if unit in ("pound", "lb"):
            kg = val * 0.453592
            if kg >= 1000:
                tons = max(1, round(kg / 1000))
                return f"{tons}-ton-{suffix}" if suffix else f"{tons}-ton"
            kg_r = max(1, round(kg))
            return f"{kg_r}-kg-{suffix}" if suffix else f"{kg_r}-kg"
        return m.group(0)

    text = hyphen_re.sub(_replace_hyphen, text)

    # 4. Medidas simples: "137 feet", "ten feet", "6 inches", "40,000 pounds", "100 yards", "5 miles"
    single_re = re.compile(
        rf"\b(?P<n>{num_pat})\s*(?P<unit>square\s+feet|sq\.?\s*ft\.?|cubic\s+feet|feet|foot|ft\.?|inches|inch|yards|yard|miles|mile|pounds|pound|lbs\.?|lb\.?|ounces|ounce|oz\.?|gallons|gallon|degrees\s+fahrenheit|°f)\b",
        flags=re.IGNORECASE,
    )

    def _replace_single(m: re.Match) -> str:
        val = parse_en_number(m.group("n"))
        unit = re.sub(r"\s+", " ", m.group("unit").lower().rstrip("."))
        if val is None:
            return m.group(0)

        if unit in ("square feet", "sq ft", "sq. ft"):
            sqm = max(1, round(val * 0.092903))
            return f"{sqm} square meters"
        if unit == "cubic feet":
            cbm = max(1, round(val * 0.0283168))
            return f"{cbm} cubic meters"
        if unit in ("feet", "foot", "ft"):
            v_str, u_str = feet_to_metric_val(val)
            return f"{v_str} {u_str}"
        if unit in ("inches", "inch"):
            cm = val * 2.54
            if cm < 2:
                return f"{cm:.1f} cm".replace(".0", "")
            return f"{round(cm)} cm"
        if unit in ("yards", "yard"):
            mt = max(1, round(val * 0.9144))
            return f"{mt} {'meter' if mt == 1 else 'meters'}"
        if unit in ("miles", "mile"):
            km = val * 1.60934
            if km < 1:
                return f"{round(km * 100) * 10} meters"
            km_r = round(km)
            return f"{km_r} km"
        if unit in ("pounds", "pound", "lbs", "lb"):
            kg = val * 0.453592
            if kg >= 1000:
                tons = round(kg / 1000)
                return f"{tons} {'ton' if tons == 1 else 'tons'}"
            kg_r = max(1, round(kg))
            return f"{kg_r} kg"
        if unit in ("ounces", "ounce", "oz"):
            g = max(1, round(val * 28.3495))
            return f"{g} grams"
        if unit in ("gallons", "gallon"):
            liters = max(1, round(val * 3.78541))
            return f"{liters} {'liter' if liters == 1 else 'liters'}"
        if unit in ("degrees fahrenheit", "°f"):
            c = round((val - 32) * 5.0 / 9.0)
            return f"{c} °C"
        return m.group(0)

    text = single_re.sub(_replace_single, text)
    return text


def post_process_pt_subtitle(text: str) -> str:
    """
    Ajustes finais no texto traduzido em Português Europeu (PT-PT):
    - Converte eventuais referências remanescentes a pés/polegadas/milhas/jardas traduzidas literalmente
    - Ajusta preposições antes de 'Oak Island' (ex.: 'de Oak Island', 'em Oak Island')
    """
    text = re.sub(
        r"\ba\s+alguns\s+pés\b",
        "a alguns metros",
        text,
        flags=re.IGNORECASE,
    )
    text = re.sub(
        r"\bcentenas\s+de\s+pés\b",
        "centenas de metros",
        text,
        flags=re.IGNORECASE,
    )
    text = re.sub(
        r"\bmais\s+alguns\s+pés\b",
        "mais alguns metros",
        text,
        flags=re.IGNORECASE,
    )
    text = re.sub(r"\bdo\s+Oak\s+Island\b", "de Oak Island", text)
    text = re.sub(r"\bno\s+Oak\s+Island\b", "em Oak Island", text)
    text = re.sub(r"\bNo\s+Oak\s+Island\b", "Em Oak Island", text)
    return text


def parse_srt_blocks(srt_content: str) -> list[dict]:
    """
    Lê um ficheiro .srt e devolve uma lista de blocos:
      [{'index': '1', 'timestamp': '00:00:02,001 --> 00:00:03,629', 'lines': ['Tonight on', 'The Curse of Oak Island...']}]
    """
    blocks = []
    raw_blocks = re.split(r"\n\s*\n", srt_content.strip())
    timestamp_re = re.compile(r"^\d{2}:\d{2}:\d{2},\d{3}\s*-->\s*\d{2}:\d{2}:\d{2},\d{3}")

    for rb in raw_blocks:
        lines = [l.strip() for l in rb.splitlines() if l.strip()]
        if len(lines) < 2:
            continue
        if timestamp_re.match(lines[1]):
            idx = lines[0]
            ts = lines[1]
            text_lines = lines[2:]
        elif timestamp_re.match(lines[0]):
            idx = str(len(blocks) + 1)
            ts = lines[0]
            text_lines = lines[1:]
        else:
            continue

        if text_lines:
            blocks.append({"index": idx, "timestamp": ts, "lines": text_lines})

    return blocks


def format_srt_blocks(blocks: list[dict]) -> str:
    """Reconstrói o conteúdo .srt mantendo exatamente os índices e tempos originais."""
    out = []
    for b in blocks:
        text_body = "\n".join(b["lines"]).strip()
        if not text_body:
            text_body = "..."
        out.append(f"{b['index']}\n{b['timestamp']}\n{text_body}")
    return "\n\n".join(out) + "\n"


def split_into_balanced_lines(text: str, target_line_count: int) -> list[str]:
    """
    Se a legenda original tinha 2 linhas (e não era diálogo com '- '), divide a frase traduzida
    em 2 linhas equilibradas para boa leitura no ecrã.
    """
    text = text.strip()
    if target_line_count <= 1 or len(text) <= 42 or "\n" in text:
        return [l.strip() for l in text.splitlines() if l.strip()]

    words = text.split()
    if len(words) <= 3:
        return [text]

    mid_char = len(text) // 2
    best_split = 1
    best_dist = len(text)
    running = 0
    for i in range(1, len(words)):
        running += len(words[i - 1]) + (1 if i > 1 else 0)
        dist = abs(running - mid_char)
        if dist < best_dist:
            best_dist = dist
            best_split = i

    line1 = " ".join(words[:best_split]).strip()
    line2 = " ".join(words[best_split:]).strip()
    return [line1, line2]


def protect_proper_nouns(text: str, proper_nouns: list[str]) -> tuple[str, dict[str, str]]:
    """
    Substitui nomes próprios por marcadores invariáveis (ex.: XPN0X) antes de enviar ao motor de tradução,
    garantindo que 'Oak Island', 'Money Pit', nomes de pessoas, etc. nunca são traduzidos.
    """
    mapping: dict[str, str] = {}
    # Ordenar por tamanho decrescente para substituir primeiro nomes compostos ("Rick Lagina" antes de "Rick")
    sorted_nouns = sorted(
        {n.strip() for n in proper_nouns if n.strip()},
        key=len,
        reverse=True,
    )

    counter = 0
    for noun in sorted_nouns:
        pattern = re.compile(rf"\b{re.escape(noun)}\b")
        if pattern.search(text):
            token = f"XPN{counter}X"
            mapping[token] = noun
            text = pattern.sub(token, text)
            counter += 1

    return text, mapping


def restore_proper_nouns(text: str, mapping: dict[str, str]) -> str:
    """Restaura os nomes próprios originais a partir dos marcadores XPN...X."""
    for token, noun in mapping.items():
        text = re.sub(re.escape(token), noun, text, flags=re.IGNORECASE)
    return text


def _post_translate_chunk(
    items: list[str],
    headers: dict[str, str],
    endpoint: str,
) -> list[str] | None:
    """Envia um lote de frases via POST multi-'q' e devolve a lista traduzida (ou None em caso de erro)."""
    post_data = [("q", text) for text in items]
    resp = requests.post(
        endpoint,
        params={"client": "dict-chrome-ex", "sl": "en", "tl": "pt-PT"},
        data=post_data,
        headers=headers,
        timeout=20,
    )
    if resp.status_code == 429:
        return None
    resp.raise_for_status()
    data = resp.json()
    if not isinstance(data, list) or len(data) != len(items):
        return None

    parsed: list[str] = []
    for item in data:
        if isinstance(item, str):
            parsed.append(item.strip())
        elif isinstance(item, list) and item:
            parsed.append(str(item[0]).strip())
        else:
            parsed.append("")
    return parsed


def _translate_single_fallback(text: str, headers: dict[str, str]) -> str:
    """Fallback individual caso um item específico venha vazio no lote."""
    endpoints = [
        ("https://translate.googleapis.com/translate_a/t", "dict-chrome-ex"),
        ("https://clients5.google.com/translate_a/t", "dict-chrome-ex"),
    ]
    for attempt in range(4):
        ep, client = endpoints[attempt % len(endpoints)]
        try:
            resp = requests.post(
                ep,
                params={"client": client, "sl": "en", "tl": "pt-PT"},
                data=[("q", text)],
                headers=headers,
                timeout=15,
            )
            if resp.status_code == 429:
                time.sleep(1.2 * (attempt + 1))
                continue
            if resp.ok:
                data = resp.json()
                if isinstance(data, list) and data:
                    val = data[0] if isinstance(data[0], str) else (str(data[0][0]) if isinstance(data[0], list) and data[0] else "")
                    if val.strip():
                        return val.strip()
        except Exception:
            time.sleep(0.8 * (attempt + 1))

    # Último recurso: endpoint single gtx
    try:
        resp = requests.post(
            "https://translate.googleapis.com/translate_a/single",
            params={"client": "gtx", "sl": "en", "tl": "pt-PT", "dt": "t"},
            data={"q": text},
            headers=headers,
            timeout=15,
        )
        if resp.ok:
            data = resp.json()
            val = "".join(part[0] for part in data[0] if part and part[0]).strip()
            if val:
                return val
    except Exception:
        pass

    return ""


def translate_batch_google_pt(sentences: list[str], proper_nouns: list[str]) -> list[str]:
    """
    Traduz um lote de frases de Inglês para Português Europeu (pt-PT) preservando nomes próprios
    e convertendo previamente unidades imperiais para métricas.
    Valida rigorosamente se o servidor devolveu alguma tradução vazia ('') e re-traduz automaticamente
    quaisquer linhas em falta para garantir 0% de perda de legendas.
    """
    if not sentences:
        return []

    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
        )
    }

    # 1. Converter unidades imperiais (feet -> meters, inches -> cm, etc.) e proteger nomes próprios por frase
    prepared_items: list[str] = []
    mappings: list[dict[str, str]] = []
    non_empty_indices: list[int] = []

    for idx, s in enumerate(sentences):
        s_clean = (s or "").strip()
        if not s_clean:
            prepared_items.append("")
            mappings.append({})
            continue
        m_s = convert_imperial_to_metric_en(s_clean)
        p_s, map_s = protect_proper_nouns(m_s, proper_nouns)
        prepared_items.append(p_s)
        mappings.append(map_s)
        non_empty_indices.append(idx)

    if not non_empty_indices:
        return ["" for _ in sentences]

    endpoints = [
        "https://clients5.google.com/translate_a/t",
        "https://translate.googleapis.com/translate_a/t",
    ]

    # Guardar resultados parciais válidos e re-tentar apenas o que vier vazio
    translated_non_empty: list[str] = [""] * len(non_empty_indices)
    pending_positions = list(range(len(non_empty_indices)))

    for attempt in range(5):
        if not pending_positions:
            break
        endpoint = endpoints[attempt % len(endpoints)]
        # Se houve falhas parciais, dividir os pendentes em sub-lotes ainda menores (máx. 10)
        sub_size = len(pending_positions) if attempt == 0 else min(10, len(pending_positions))
        next_pending: list[int] = []

        for s_start in range(0, len(pending_positions), sub_size):
            chunk_pos = pending_positions[s_start : s_start + sub_size]
            chunk_texts = [prepared_items[non_empty_indices[p]] for p in chunk_pos]
            try:
                parsed = _post_translate_chunk(chunk_texts, headers, endpoint)
            except Exception:
                parsed = None

            if parsed is None:
                next_pending.extend(chunk_pos)
                time.sleep(0.8 * (attempt + 1))
                continue

            for local_i, pos in enumerate(chunk_pos):
                val = parsed[local_i]
                if val:
                    translated_non_empty[pos] = val
                else:
                    next_pending.append(pos)

        pending_positions = next_pending
        if pending_positions:
            time.sleep(0.7 * (attempt + 1))

    # Se ainda restar algum item específico vazio, traduzir individualmente
    for pos in pending_positions:
        orig_idx = non_empty_indices[pos]
        val = _translate_single_fallback(prepared_items[orig_idx], headers)
        if val:
            translated_non_empty[pos] = val
        else:
            # Nunca substituir uma fala real por "..." — manter texto original como último recurso
            translated_non_empty[pos] = prepared_items[orig_idx]

    # 3. Restaurar nomes próprios e aplicar pós-processamento PT-PT
    out_lines = [""] * len(sentences)
    for pos, orig_idx in enumerate(non_empty_indices):
        raw_t = translated_non_empty[pos]
        restored = restore_proper_nouns(raw_t, mappings[orig_idx])
        restored = post_process_pt_subtitle(restored)
        out_lines[orig_idx] = restored.strip() or sentences[orig_idx].strip()

    return out_lines


def translate_srt_file_to_pt(
    input_srt_path: str,
    output_srt_path: str,
    proper_nouns: list[str] | None = None,
    progress_callback=None,
) -> tuple[bool, str]:
    """
    Traduz um ficheiro .srt completo para Português Europeu (PT-PT), mantendo os tempos originais,
    convertendo medidas imperiais para o sistema métrico e preservando nomes próprios.
    """
    if proper_nouns is None:
        proper_nouns = DEFAULT_PROPER_NOUNS

    try:
        with open(input_srt_path, "r", encoding="utf-8", errors="replace") as f:
            srt_content = f.read()
    except Exception as e:
        return False, f"Erro ao ler ficheiro SRT original: {e}"

    blocks = parse_srt_blocks(srt_content)
    if not blocks:
        return False, "Nenhum bloco de legenda válido encontrado no ficheiro .SRT."

    # Preparar unidades de tradução por bloco:
    # Se um bloco tiver linhas de diálogo (começadas por '-'), traduz cada fala separadamente;
    # caso contrário, junta as linhas do bloco numa única frase para tradução gramaticalmente perfeita.
    units_to_translate: list[str] = []
    block_meta: list[tuple[int, bool, int]] = []  # (block_idx, is_dialogue_lines, num_lines)

    for b_idx, b in enumerate(blocks):
        lines = b["lines"]
        is_dialogue = any(l.lstrip().startswith("-") for l in lines) and len(lines) > 1
        if is_dialogue:
            for l in lines:
                clean_l = re.sub(r"^-\s*", "", l.strip())
                units_to_translate.append(clean_l)
            block_meta.append((b_idx, True, len(lines)))
        else:
            joined_sentence = " ".join(l.strip() for l in lines)
            units_to_translate.append(joined_sentence)
            block_meta.append((b_idx, False, len(lines)))

    # Dividir em lotes seguros (máx. 25 frases ou ~1100 caracteres por pedido)
    # para evitar que o servidor devolva traduções vazias em lotes grandes
    max_batch_items = 25
    max_batch_chars = 1100
    batches: list[tuple[int, list[str]]] = []
    cur_start = 0
    cur_items: list[str] = []
    cur_chars = 0

    for idx_u, text_u in enumerate(units_to_translate):
        if cur_items and (len(cur_items) >= max_batch_items or cur_chars + len(text_u) > max_batch_chars):
            batches.append((cur_start, cur_items))
            cur_start = idx_u
            cur_items = []
            cur_chars = 0
        cur_items.append(text_u)
        cur_chars += len(text_u)
    if cur_items:
        batches.append((cur_start, cur_items))

    translated_units = [""] * len(units_to_translate)
    completed_batches = 0
    total_batches = len(batches)

    try:
        with ThreadPoolExecutor(max_workers=2) as executor:
            future_to_start = {
                executor.submit(translate_batch_google_pt, batch_items, proper_nouns): start_idx
                for start_idx, batch_items in batches
            }
            for fut in as_completed(future_to_start):
                start_idx = future_to_start[fut]
                result_list = fut.result()
                for offset, val in enumerate(result_list):
                    translated_units[start_idx + offset] = val
                completed_batches += 1
                if progress_callback:
                    progress_callback(completed_batches, total_batches)
    except Exception as e:
        return False, f"Erro durante a tradução para Português: {e}"

    # Reconstruir os blocos com o texto traduzido mantendo os timestamps originais intactos
    cursor = 0
    translated_blocks = []
    for b_idx, is_dialogue, num_lines in block_meta:
        orig_block = blocks[b_idx]
        if is_dialogue:
            new_lines = []
            for i in range(num_lines):
                orig_line = orig_block["lines"][i].strip()
                t_line = translated_units[cursor + i]
                if orig_line.startswith("-"):
                    new_lines.append(f"- {t_line.lstrip('- ').strip()}")
                else:
                    new_lines.append(t_line)
            cursor += num_lines
        else:
            t_sentence = translated_units[cursor]
            cursor += 1
            new_lines = split_into_balanced_lines(t_sentence, num_lines)

        translated_blocks.append(
            {
                "index": orig_block["index"],
                "timestamp": orig_block["timestamp"],
                "lines": new_lines,
            }
        )

    final_srt = format_srt_blocks(translated_blocks)
    try:
        with open(output_srt_path, "w", encoding="utf-8") as f:
            f.write(final_srt)
    except Exception as e:
        return False, f"Erro ao guardar ficheiro SRT traduzido: {e}"

    return True, output_srt_path


def build_pt_translated_srt_path(video_or_srt_path: str, stream: dict | None = None, total_translated: int = 1) -> str:
    """
    Gera o nome do ficheiro traduzido adicionando '-pt' antes da extensão '.srt'.
    Exemplo:
      The Curse Of Oak Island S14E02.mkv -> The Curse Of Oak Island S14E02-pt.srt
      Se houver mais do que uma faixa traduzida (ex: normal + SDH):
      The Curse Of Oak Island S14E02-sdh-pt.srt
    """
    p = Path(video_or_srt_path)
    stem = p.stem
    # Se vier de um ficheiro .en.srt já extraído, retirar o sufixo .en para ficar NomeDoVideo-pt.srt
    for lang_suf in (".en", ".eng", ".es", ".spa", ".fr", ".fre"):
        if stem.lower().endswith(lang_suf):
            stem = stem[: -len(lang_suf)]
            break

    if stream and total_translated > 1 and stream.get("is_sdh"):
        return str(p.parent / f"{stem}-sdh-pt.srt")
    return str(p.parent / f"{stem}-pt.srt")


def get_ffmpeg_binary() -> str:
    """Obtém o caminho do executável ffmpeg (do sistema ou via imageio-ffmpeg)."""
    sys_ffmpeg = shutil.which("ffmpeg")
    if sys_ffmpeg:
        return sys_ffmpeg
    if imageio_ffmpeg is not None:
        try:
            return imageio_ffmpeg.get_ffmpeg_exe()
        except Exception:
            pass
    raise FileNotFoundError(
        "FFmpeg não encontrado! Instale o pacote 'imageio-ffmpeg' (pip install imageio-ffmpeg) ou o FFmpeg no sistema."
    )


def probe_subtitle_streams(video_path: str, ffmpeg_exe: str) -> list[dict]:
    """Analisa um ficheiro de vídeo com o FFmpeg e devolve a lista de faixas de legendas embebidas."""
    creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
    proc = subprocess.run(
        [ffmpeg_exe, "-hide_banner", "-i", video_path],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        creationflags=creationflags,
    )
    output = proc.stderr or ""
    lines = output.splitlines()

    streams = []
    current_stream = None
    in_metadata = False

    stream_regex = re.compile(
        r"^\s*Stream #0:(\d+)(?:\(([^)]+)\))?:\s*Subtitle:\s*([a-zA-Z0-9_]+)(.*)"
    )

    sub_idx = 0
    for line in lines:
        m = stream_regex.match(line)
        if m:
            if current_stream:
                streams.append(current_stream)
            stream_id = int(m.group(1))
            lang = (m.group(2) or "und").strip().lower()
            codec = (m.group(3) or "unknown").strip().lower()
            extra_info = (m.group(4) or "").strip()

            is_forced = "forced" in extra_info.lower()
            is_hearing_impaired = "hearing impaired" in extra_info.lower() or "sdh" in extra_info.lower()

            current_stream = {
                "stream_index": stream_id,
                "sub_index": sub_idx,
                "lang": lang,
                "codec": codec,
                "extra": extra_info,
                "title": "",
                "duration": "",
                "is_sdh": is_hearing_impaired,
                "is_forced": is_forced,
                "is_text": codec not in IMAGE_SUBTITLE_CODECS,
                "video_path": video_path,
            }
            sub_idx += 1
            in_metadata = False
            continue

        if re.match(r"^\s*Stream #\d+:\d+", line):
            if current_stream:
                streams.append(current_stream)
                current_stream = None
            in_metadata = False
            continue

        if current_stream is not None:
            if re.match(r"^\s*Metadata:\s*$", line):
                in_metadata = True
                continue
            if in_metadata:
                meta_match = re.match(r"^\s*([A-Za-z0-9_\-]+)\s*:\s*(.+)$", line)
                if meta_match:
                    k = meta_match.group(1).strip().lower()
                    v = meta_match.group(2).strip()
                    if k == "title" and not current_stream["title"]:
                        current_stream["title"] = v
                        if "sdh" in v.lower() or "hearing" in v.lower() or "cc" in v.lower():
                            current_stream["is_sdh"] = True
                        if "forced" in v.lower() or "forçada" in v.lower():
                            current_stream["is_forced"] = True
                    elif k.startswith("duration") and not current_stream["duration"]:
                        current_stream["duration"] = v[:12]

    if current_stream:
        streams.append(current_stream)

    return streams


def normalize_lang_code(lang: str, title: str = "") -> str:
    """Devolve o código curto normalizado ('pt', 'en', 'es', 'fr' ou o próprio código ISO)."""
    lang_clean = (lang or "und").lower().strip()
    title_clean = (title or "").lower()

    for short_code, aliases in LANGUAGE_ALIASES.items():
        if lang_clean in aliases:
            return short_code
        for alias in aliases:
            if len(alias) > 3 and alias in title_clean:
                return short_code

    if len(lang_clean) == 3:
        iso3_to_2 = {
            "por": "pt", "eng": "en", "spa": "es", "fre": "fr", "fra": "fr",
            "ger": "de", "deu": "de", "ita": "it", "jpn": "ja", "chi": "zh",
            "zho": "zh", "rus": "ru", "dut": "nl", "nld": "nl", "pol": "pl",
        }
        return iso3_to_2.get(lang_clean, lang_clean)
    return lang_clean


def clean_ass_tags_in_srt(srt_text: str, strip_formatting: bool = True) -> str:
    """
    Normaliza quebras de linha e remove todas as tags HTML (<i>, <b>, <u>, <font...>, etc.)
    e indicações de formatação/estilo ASS/SSA/SubRip ({\\an8}, {y:i}, etc.),
    mantendo apenas o texto original limpo, números de sequência e timestamps originais.
    """
    cleaned_lines = []
    timestamp_re = re.compile(r"^\d{2}:\d{2}:\d{2},\d{3}\s*-->\s*\d{2}:\d{2}:\d{2},\d{3}")

    for line in srt_text.splitlines():
        if timestamp_re.match(line) or line.strip().isdigit():
            cleaned_lines.append(line.strip())
        else:
            txt = re.sub(r"\{[^}]*\}", "", line)
            if strip_formatting:
                txt = re.sub(r"</?[a-zA-Z][^>]*>", "", txt)
                txt = html.unescape(txt)
            else:
                txt = re.sub(r"</?font[^>]*>", "", txt, flags=re.IGNORECASE)
            cleaned_lines.append(txt.strip() if txt.strip() else "")

    return "\n".join(cleaned_lines).strip() + "\n"


def build_output_srt_path(video_path: str, stream: dict, total_for_same_lang: int, include_lang_suffix: bool = True) -> str:
    """Gera o caminho do ficheiro .srt original extraído na mesma pasta do vídeo."""
    p = Path(video_path)
    stem = p.stem
    parent = p.parent
    short_lang = normalize_lang_code(stream["lang"], stream["title"])

    suffix_parts = []
    if include_lang_suffix and short_lang and short_lang != "und":
        suffix_parts.append(short_lang)
    elif not include_lang_suffix and total_for_same_lang > 1 and short_lang != "und":
        suffix_parts.append(short_lang)

    if total_for_same_lang > 1:
        if stream.get("is_sdh"):
            suffix_parts.append("sdh")
        elif stream.get("is_forced"):
            suffix_parts.append("forced")

    if suffix_parts:
        candidate = parent / f"{stem}.{'.'.join(suffix_parts)}.srt"
    else:
        candidate = parent / f"{stem}.srt"

    return str(candidate)


def extract_subtitle_to_srt(
    video_path: str,
    stream_index: int,
    output_srt_path: str,
    ffmpeg_exe: str,
    strip_formatting: bool = True,
) -> tuple[bool, str]:
    """Extrai a faixa `0:{stream_index}` do ficheiro de vídeo para `.srt` mantendo os tempos originais."""
    creationflags = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0
    cmd = [
        ffmpeg_exe,
        "-hide_banner",
        "-y",
        "-i", video_path,
        "-map", f"0:{stream_index}",
        "-c:s", "srt",
        output_srt_path,
    ]
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        creationflags=creationflags,
    )
    if proc.returncode != 0 or not os.path.exists(output_srt_path):
        err_msg = (proc.stderr or "Erro desconhecido no FFmpeg").strip().splitlines()[-5:]
        return False, "\n".join(err_msg)

    try:
        with open(output_srt_path, "r", encoding="utf-8", errors="replace") as f:
            content = f.read()
        content = clean_ass_tags_in_srt(content, strip_formatting=strip_formatting)
        with open(output_srt_path, "w", encoding="utf-8") as f:
            f.write(content)
    except Exception as e:
        return False, f"Extraído mas erro ao pós-processar texto UTF-8: {e}"

    return True, output_srt_path


class SubtitleExtractorApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Extrator e Tradutor de Legendas por Pasta (PT-PT | Sistema Métrico | Nomes Próprios)")
        self.geometry("1160x820")
        self.minsize(980, 680)

        self.ffmpeg_exe = None
        self.current_folder: str = os.getcwd()
        # Lista de vídeos na pasta: [{'path': str, 'name': str, 'size_str': str, 'has_pt_srt': bool, 'selected': bool, 'streams': list[dict]}]
        self.folder_videos: list[dict] = []
        self.detected_streams: list[dict] = []
        self.last_extracted_files: list[str] = []
        self.proper_nouns: list[str] = list(DEFAULT_PROPER_NOUNS)

        # Variáveis de preferência
        self.lang_vars = {
            "pt": tk.BooleanVar(value=True),
            "en": tk.BooleanVar(value=True),
            "es": tk.BooleanVar(value=False),
            "fr": tk.BooleanVar(value=False),
        }
        self.all_langs_var = tk.BooleanVar(value=False)
        self.avoid_duplicate_sdh_var = tk.BooleanVar(value=True)
        self.include_subfolders_var = tk.BooleanVar(value=False)
        self.include_lang_suffix_var = tk.BooleanVar(value=True)
        self.strip_html_tags_var = tk.BooleanVar(value=True)
        self.auto_translate_pt_var = tk.BooleanVar(value=True)

        self._configure_styles()
        self._build_ui()
        self._init_ffmpeg_and_scan_default()

    def _configure_styles(self):
        style = ttk.Style(self)
        if "vista" in style.theme_names():
            style.theme_use("vista")
        elif "clam" in style.theme_names():
            style.theme_use("clam")

        style.configure("Header.TLabel", font=("Segoe UI", 13, "bold"))
        style.configure("SubHeader.TLabel", font=("Segoe UI", 9))
        style.configure("Primary.TButton", font=("Segoe UI", 10, "bold"), padding=(12, 6))
        style.configure("Action.TButton", font=("Segoe UI", 9), padding=(8, 4))
        style.configure("Treeview", rowheight=25, font=("Segoe UI", 9))
        style.configure("Treeview.Heading", font=("Segoe UI", 9, "bold"))

    def _build_ui(self):
        main_frame = ttk.Frame(self, padding=10)
        main_frame.pack(fill=tk.BOTH, expand=True)

        # 1. Cabeçalho
        header_frame = ttk.Frame(main_frame)
        header_frame.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(
            header_frame,
            text="Extrator e Tradutor de Legendas Embebidas (.SRT -> -pt.srt)",
            style="Header.TLabel",
        ).pack(side=tk.LEFT)

        self.status_badge = ttk.Label(
            header_frame,
            text="A verificar motor FFmpeg...",
            style="SubHeader.TLabel",
            foreground="#0066cc",
        )
        self.status_badge.pack(side=tk.RIGHT)

        # 2. Seleção da Pasta de Vídeos
        folder_group = ttk.LabelFrame(main_frame, text=" 1. Escolher Pasta de Vídeos ", padding=8)
        folder_group.pack(fill=tk.X, pady=(0, 6))

        self.folder_path_var = tk.StringVar(value=self.current_folder)
        entry_folder = ttk.Entry(folder_group, textvariable=self.folder_path_var, font=("Segoe UI", 9))
        entry_folder.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 8))
        entry_folder.bind("<Return>", lambda e: self.load_folder(self.folder_path_var.get()))

        ttk.Button(
            folder_group,
            text="Escolher Pasta...",
            style="Action.TButton",
            command=self.browse_folder,
        ).pack(side=tk.LEFT, padx=(0, 6))

        ttk.Button(
            folder_group,
            text="Atualizar Pasta",
            style="Action.TButton",
            command=lambda: self.load_folder(self.folder_path_var.get()),
        ).pack(side=tk.LEFT, padx=(0, 10))

        ttk.Checkbutton(
            folder_group,
            text="Incluir subpastas",
            variable=self.include_subfolders_var,
            command=lambda: self.load_folder(self.folder_path_var.get()),
        ).pack(side=tk.LEFT)

        # 3. Lista de Ficheiros de Vídeo na Pasta
        videos_group = ttk.LabelFrame(
            main_frame,
            text=" 2. Escolher Ficheiros de Vídeo na Pasta (clique ou duplo clique para marcar/desmarcar) ",
            padding=8,
        )
        videos_group.pack(fill=tk.BOTH, expand=True, pady=(0, 6))

        videos_top_bar = ttk.Frame(videos_group)
        videos_top_bar.pack(fill=tk.X, pady=(0, 6))

        ttk.Button(
            videos_top_bar,
            text="Selecionar Todos os Vídeos",
            style="Action.TButton",
            command=lambda: self.set_all_videos_selection(True),
        ).pack(side=tk.LEFT, padx=(0, 6))

        ttk.Button(
            videos_top_bar,
            text="Desmarcar Todos",
            style="Action.TButton",
            command=lambda: self.set_all_videos_selection(False),
        ).pack(side=tk.LEFT, padx=(0, 6))

        ttk.Button(
            videos_top_bar,
            text="Selecionar Apenas Vídeos Sem Legenda (-pt.srt)",
            style="Action.TButton",
            command=self.select_only_videos_without_pt_srt,
        ).pack(side=tk.LEFT, padx=(0, 6))

        self.videos_count_label = ttk.Label(
            videos_top_bar,
            text="0 ficheiros encontrados",
            font=("Segoe UI", 9, "bold"),
            foreground="#333333",
        )
        self.videos_count_label.pack(side=tk.RIGHT)

        v_columns = ("selected", "filename", "size", "tracks_count", "existing_srt")
        self.videos_tree = ttk.Treeview(
            videos_group,
            columns=v_columns,
            show="headings",
            selectmode="browse",
            height=5,
        )
        self.videos_tree.heading("selected", text="Escolher?")
        self.videos_tree.heading("filename", text="Ficheiro de Vídeo na Pasta")
        self.videos_tree.heading("size", text="Tamanho")
        self.videos_tree.heading("tracks_count", text="Faixas Embebidas")
        self.videos_tree.heading("existing_srt", text="Legendas .SRT na Pasta")

        self.videos_tree.column("selected", width=80, anchor=tk.CENTER, stretch=False)
        self.videos_tree.column("filename", width=480, anchor=tk.W)
        self.videos_tree.column("size", width=100, anchor=tk.CENTER, stretch=False)
        self.videos_tree.column("tracks_count", width=140, anchor=tk.CENTER, stretch=False)
        self.videos_tree.column("existing_srt", width=240, anchor=tk.W)

        v_scroll = ttk.Scrollbar(videos_group, orient=tk.VERTICAL, command=self.videos_tree.yview)
        self.videos_tree.configure(yscrollcommand=v_scroll.set)

        self.videos_tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        v_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        self.videos_tree.bind("<Double-1>", self.on_video_tree_toggle)
        self.videos_tree.bind("<ButtonRelease-1>", self.on_video_tree_click)

        # 4. Filtro de Idiomas e Opções de Tradução
        options_group = ttk.LabelFrame(
            main_frame,
            text=" 3. Opções de Extração e Tradução para Português (-pt.srt) ",
            padding=8,
        )
        options_group.pack(fill=tk.X, pady=(0, 6))

        lang_row = ttk.Frame(options_group)
        lang_row.pack(fill=tk.X, pady=(0, 4))

        ttk.Label(lang_row, text="Idiomas a extrair:", font=("Segoe UI", 9, "bold")).pack(
            side=tk.LEFT, padx=(0, 10)
        )

        for code, label in LANGUAGE_LABELS.items():
            cb = ttk.Checkbutton(
                lang_row,
                text=label,
                variable=self.lang_vars[code],
                command=self.apply_language_filter,
            )
            cb.pack(side=tk.LEFT, padx=(0, 14))

        ttk.Checkbutton(
            lang_row,
            text="Todos os idiomas",
            variable=self.all_langs_var,
            command=self.apply_language_filter,
        ).pack(side=tk.LEFT, padx=(6, 0))

        prefs_row = ttk.Frame(options_group)
        prefs_row.pack(fill=tk.X, pady=(0, 4))

        ttk.Checkbutton(
            prefs_row,
            text="Preferir legenda normal (ignorar SDH duplicada)",
            variable=self.avoid_duplicate_sdh_var,
            command=self.apply_language_filter,
        ).pack(side=tk.LEFT, padx=(0, 16))

        ttk.Checkbutton(
            prefs_row,
            text="Traduzir após extração para Português (-pt.srt) com conversão métrica (pés -> metros)",
            variable=self.auto_translate_pt_var,
            command=self.refresh_table_outputs,
        ).pack(side=tk.LEFT)

        nouns_row = ttk.Frame(options_group)
        nouns_row.pack(fill=tk.X)

        ttk.Label(
            nouns_row,
            text="Nomes próprios protegidos (não traduzir):",
            font=("Segoe UI", 9, "bold"),
        ).pack(side=tk.LEFT, padx=(0, 8))

        self.nouns_entry_var = tk.StringVar(value=", ".join(self.proper_nouns[:18]) + ", ...")
        ttk.Label(
            nouns_row,
            textvariable=self.nouns_entry_var,
            foreground="#444444",
            font=("Segoe UI", 9),
        ).pack(side=tk.LEFT, fill=tk.X, expand=True)

        ttk.Button(
            nouns_row,
            text="Editar Nomes Próprios...",
            style="Action.TButton",
            command=self.open_proper_nouns_dialog,
        ).pack(side=tk.RIGHT)

        # 5. Tabela de Faixas de Legendas dos Vídeos Selecionados
        tracks_group = ttk.LabelFrame(
            main_frame,
            text=" 4. Faixas de Legendas dos Vídeos Escolhidos (duplo clique para alternar seleção da faixa) ",
            padding=8,
        )
        tracks_group.pack(fill=tk.BOTH, expand=True, pady=(0, 6))

        columns = ("selected", "video", "stream", "lang", "codec", "title", "output_file", "pt_file")
        self.tree = ttk.Treeview(tracks_group, columns=columns, show="headings", selectmode="browse", height=5)

        self.tree.heading("selected", text="Extrair?")
        self.tree.heading("video", text="Ficheiro de Vídeo")
        self.tree.heading("stream", text="Faixa")
        self.tree.heading("lang", text="Idioma")
        self.tree.heading("codec", text="Formato")
        self.tree.heading("title", text="Título Original")
        self.tree.heading("output_file", text="SRT Extraído")
        self.tree.heading("pt_file", text="SRT Traduzido (-pt.srt)")

        self.tree.column("selected", width=65, anchor=tk.CENTER, stretch=False)
        self.tree.column("video", width=180, anchor=tk.W)
        self.tree.column("stream", width=55, anchor=tk.CENTER, stretch=False)
        self.tree.column("lang", width=65, anchor=tk.CENTER, stretch=False)
        self.tree.column("codec", width=65, anchor=tk.CENTER, stretch=False)
        self.tree.column("title", width=180, anchor=tk.W)
        self.tree.column("output_file", width=210, anchor=tk.W)
        self.tree.column("pt_file", width=210, anchor=tk.W)

        tree_scroll = ttk.Scrollbar(tracks_group, orient=tk.VERTICAL, command=self.tree.yview)
        self.tree.configure(yscrollcommand=tree_scroll.set)

        self.tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        tree_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        self.tree.bind("<Double-1>", self.on_tree_double_click)
        self.tree.bind("<ButtonRelease-1>", self.on_track_tree_click)

        # 6. Barra de Ações e Progresso
        action_frame = ttk.Frame(main_frame)
        action_frame.pack(fill=tk.X, pady=(0, 6))

        self.btn_extract = ttk.Button(
            action_frame,
            text="Extrair e Traduzir dos Vídeos Escolhidos (.SRT + -pt.srt)",
            style="Primary.TButton",
            command=self.start_extraction,
        )
        self.btn_extract.pack(side=tk.LEFT, padx=(0, 8))

        ttk.Button(
            action_frame,
            text="Traduzir .SRT Já Extraídos da Pasta",
            style="Primary.TButton",
            command=self.translate_extracted_srts_in_folder,
        ).pack(side=tk.LEFT, padx=(0, 8))

        ttk.Button(
            action_frame,
            text="Escolher Ficheiro(s) .SRT...",
            style="Action.TButton",
            command=self.translate_existing_srt_dialog,
        ).pack(side=tk.LEFT, padx=(0, 6))

        ttk.Button(
            action_frame,
            text="Pré-visualizar .SRT",
            style="Action.TButton",
            command=self.preview_selected_srt,
        ).pack(side=tk.LEFT, padx=(0, 6))

        ttk.Button(
            action_frame,
            text="Guardar Cópia Como...",
            style="Action.TButton",
            command=self.save_copy_as,
        ).pack(side=tk.LEFT, padx=(0, 6))

        ttk.Button(
            action_frame,
            text="Abrir Pasta",
            style="Action.TButton",
            command=self.open_video_folder,
        ).pack(side=tk.RIGHT)

        # 7. Área de Registo (Log) e Pré-visualização Rápida
        log_group = ttk.LabelFrame(
            main_frame,
            text=" Registo de Atividade e Pré-visualização de Legendas (.SRT / -pt.srt) ",
            padding=6,
        )
        log_group.pack(fill=tk.BOTH, expand=False)

        self.log_text = scrolledtext.ScrolledText(
            log_group,
            height=7,
            font=("Consolas", 9),
            bg="#1e1e1e",
            fg="#d4d4d4",
            insertbackground="white",
        )
        self.log_text.pack(fill=tk.BOTH, expand=True)

    def log(self, message: str):
        self.log_text.insert(tk.END, message + "\n")
        self.log_text.see(tk.END)
        self.update_idletasks()

    def open_proper_nouns_dialog(self):
        win = tk.Toplevel(self)
        win.title("Nomes Próprios Protegidos (Não Traduzir)")
        win.geometry("560x420")

        ttk.Label(
            win,
            text="Introduza um nome próprio por linha (ex.: Oak Island, Money Pit, nomes de personagens):",
            font=("Segoe UI", 9, "bold"),
        ).pack(anchor=tk.W, padx=10, pady=(10, 4))

        txt = scrolledtext.ScrolledText(win, font=("Consolas", 10), height=16)
        txt.pack(fill=tk.BOTH, expand=True, padx=10, pady=4)
        txt.insert(tk.END, "\n".join(self.proper_nouns))

        def save_nouns():
            lines = [l.strip() for l in txt.get("1.0", tk.END).splitlines() if l.strip()]
            self.proper_nouns = lines
            preview = ", ".join(self.proper_nouns[:18]) + (", ..." if len(self.proper_nouns) > 18 else "")
            self.nouns_entry_var.set(preview)
            win.destroy()

        btn_bar = ttk.Frame(win, padding=10)
        btn_bar.pack(fill=tk.X)
        ttk.Button(btn_bar, text="Guardar Lista", style="Primary.TButton", command=save_nouns).pack(side=tk.RIGHT)

    def _init_ffmpeg_and_scan_default(self):
        try:
            self.ffmpeg_exe = get_ffmpeg_binary()
            self.status_badge.config(text="Motor FFmpeg pronto", foreground="#107c41")
            self.log(f"[OK] Motor FFmpeg detetado: {self.ffmpeg_exe}")
        except Exception as e:
            self.status_badge.config(text="Erro: FFmpeg não encontrado", foreground="#d83b01")
            self.log(f"[ERRO] {e}")
            messagebox.showerror("FFmpeg não encontrado", str(e))
            return

        self.load_folder(self.current_folder)

    def browse_folder(self):
        initial_dir = self.current_folder if os.path.isdir(self.current_folder) else os.getcwd()
        folder = filedialog.askdirectory(
            title="Escolher Pasta com Ficheiros de Vídeo",
            initialdir=initial_dir,
            mustexist=True,
        )
        if folder:
            self.folder_path_var.set(folder)
            self.load_folder(folder)

    @staticmethod
    def _format_file_size(num_bytes: int) -> str:
        if num_bytes >= 1024 ** 3:
            return f"{num_bytes / (1024 ** 3):.2f} GB"
        return f"{num_bytes / (1024 ** 2):.1f} MB"

    @staticmethod
    def _check_existing_srts_for_video(video_path: str) -> tuple[bool, str]:
        p = Path(video_path)
        parent = p.parent
        stem = p.stem
        pt_srt = parent / f"{stem}-pt.srt"
        en_srt = parent / f"{stem}.en.srt"
        plain_srt = parent / f"{stem}.srt"

        found = []
        has_pt = pt_srt.exists()
        if has_pt:
            found.append("-pt.srt")
        if en_srt.exists():
            found.append(".en.srt")
        if plain_srt.exists():
            found.append(".srt")

        if found:
            return has_pt, "Já existe: " + ", ".join(found)
        return False, "Nenhuma extraída"

    def load_folder(self, folder_path: str):
        if not self.ffmpeg_exe:
            return
        folder_path = (folder_path or "").strip()
        if not folder_path or not os.path.isdir(folder_path):
            messagebox.showwarning("Pasta Inválida", f"A pasta indicada não existe:\n{folder_path}")
            return

        self.current_folder = str(Path(folder_path).resolve())
        self.folder_path_var.set(self.current_folder)
        self.log(f"\n[PASTA] A procurar ficheiros de vídeo em: {self.current_folder} ...")

        root_p = Path(self.current_folder)
        if self.include_subfolders_var.get():
            candidates = sorted(root_p.rglob("*"))
        else:
            candidates = sorted(root_p.iterdir())

        video_files = [
            p for p in candidates if p.is_file() and p.suffix.lower() in VIDEO_EXTENSIONS
        ]

        self.folder_videos.clear()
        for vp in video_files:
            v_str = str(vp)
            try:
                sz = self._format_file_size(vp.stat().st_size)
            except Exception:
                sz = "-"
            has_pt, srt_status = self._check_existing_srts_for_video(v_str)
            streams = probe_subtitle_streams(v_str, self.ffmpeg_exe)
            for s in streams:
                s["selected"] = True

            self.folder_videos.append(
                {
                    "path": v_str,
                    "name": vp.name,
                    "rel_name": str(vp.relative_to(root_p)) if self.include_subfolders_var.get() else vp.name,
                    "size_str": sz,
                    "has_pt_srt": has_pt,
                    "srt_status": srt_status,
                    "selected": True,
                    "streams": streams,
                }
            )

        if not self.folder_videos:
            self.log(f"  -> Nenhum ficheiro de vídeo encontrado na pasta.")
        else:
            self.log(
                f"  -> Encontrados {len(self.folder_videos)} ficheiro(s) de vídeo. "
                "Marque/desmarque na lista os ficheiros que pretende extrair."
            )

        self.refresh_videos_tree()
        self.rebuild_detected_streams_from_selected_videos()

    def refresh_videos_tree(self):
        for item in self.videos_tree.get_children():
            self.videos_tree.delete(item)

        selected_count = 0
        for idx, v in enumerate(self.folder_videos):
            has_pt, srt_status = self._check_existing_srts_for_video(v["path"])
            v["has_pt_srt"] = has_pt
            v["srt_status"] = srt_status

            is_sel = v.get("selected", False)
            if is_sel:
                selected_count += 1
            sel_text = "☑ Sim" if is_sel else "☐ Não"
            n_tracks = len(v["streams"])
            tracks_info = f"{n_tracks} faixa(s)" if n_tracks > 0 else "Sem legendas"

            self.videos_tree.insert(
                "",
                tk.END,
                iid=str(idx),
                values=(
                    sel_text,
                    v["rel_name"],
                    v["size_str"],
                    tracks_info,
                    srt_status,
                ),
            )

        total = len(self.folder_videos)
        self.videos_count_label.config(
            text=f"{selected_count} de {total} vídeo(s) selecionado(s)"
        )

    def on_video_tree_click(self, event):
        region = self.videos_tree.identify_region(event.x, event.y)
        if region != "cell":
            return
        col = self.videos_tree.identify_column(event.x)
        # Se clicou diretamente na primeira coluna ("Escolher?"), alterna logo com 1 clique
        if col == "#1":
            self.on_video_tree_toggle(event)

    def on_video_tree_toggle(self, event):
        item_id = self.videos_tree.identify_row(event.y)
        if not item_id:
            return
        idx = int(item_id)
        if 0 <= idx < len(self.folder_videos):
            self.folder_videos[idx]["selected"] = not self.folder_videos[idx].get("selected", False)
            self.refresh_videos_tree()
            self.rebuild_detected_streams_from_selected_videos()

    def set_all_videos_selection(self, select: bool):
        for v in self.folder_videos:
            v["selected"] = select
        self.refresh_videos_tree()
        self.rebuild_detected_streams_from_selected_videos()

    def select_only_videos_without_pt_srt(self):
        for v in self.folder_videos:
            has_pt, _ = self._check_existing_srts_for_video(v["path"])
            v["selected"] = not has_pt
        self.refresh_videos_tree()
        self.rebuild_detected_streams_from_selected_videos()

    def rebuild_detected_streams_from_selected_videos(self):
        self.detected_streams.clear()
        for v in self.folder_videos:
            if v.get("selected"):
                for s in v["streams"]:
                    self.detected_streams.append(s)
        self.apply_language_filter()

    def should_select_stream(self, stream: dict, all_streams_in_video: list[dict]) -> bool:
        if not stream.get("is_text", True):
            return False

        short_lang = normalize_lang_code(stream["lang"], stream["title"])

        if not self.all_langs_var.get():
            active_langs = {code for code, var in self.lang_vars.items() if var.get()}
            if short_lang not in active_langs:
                # Se a faixa tiver idioma 'und' (indefinido no contentor MKV, muito comum em releases em Inglês)
                # e o vídeo não tiver nenhuma outra faixa explícita nos idiomas ativos, seleciona-a automaticamente!
                if short_lang == "und":
                    has_explicit_active = any(
                        normalize_lang_code(o["lang"], o["title"]) in active_langs and o.get("is_text", True)
                        for o in all_streams_in_video
                    )
                    if has_explicit_active:
                        return False
                else:
                    return False

        if self.avoid_duplicate_sdh_var.get() and stream.get("is_sdh"):
            has_normal_same_lang = any(
                normalize_lang_code(other["lang"], other["title"]) == short_lang
                and not other.get("is_sdh")
                and not other.get("is_forced")
                and other.get("is_text", True)
                for other in all_streams_in_video
            )
            if has_normal_same_lang:
                return False

        return True

    def apply_language_filter(self):
        by_video: dict[str, list[dict]] = {}
        for s in self.detected_streams:
            by_video.setdefault(s["video_path"], []).append(s)

        for vpath, vstreams in by_video.items():
            for s in vstreams:
                s["selected"] = self.should_select_stream(s, vstreams)

        self.refresh_table_outputs()

    def refresh_table_outputs(self):
        for item in self.tree.get_children():
            self.tree.delete(item)

        lang_counts: dict[tuple[str, str], int] = {}
        selected_per_video: dict[str, int] = {}
        for s in self.detected_streams:
            if s.get("selected"):
                key = (s["video_path"], normalize_lang_code(s["lang"], s["title"]))
                lang_counts[key] = lang_counts.get(key, 0) + 1
                selected_per_video[s["video_path"]] = selected_per_video.get(s["video_path"], 0) + 1

        used_paths: dict[str, int] = {}
        for idx, s in enumerate(self.detected_streams):
            short_lang = normalize_lang_code(s["lang"], s["title"])
            key = (s["video_path"], short_lang)
            total_same = lang_counts.get(key, 1)

            out_path = build_output_srt_path(
                s["video_path"],
                s,
                total_for_same_lang=total_same,
                include_lang_suffix=self.include_lang_suffix_var.get(),
            )
            if s.get("selected"):
                if out_path in used_paths:
                    used_paths[out_path] += 1
                    p = Path(out_path)
                    out_path = str(p.with_name(f"{p.stem}.track{s['stream_index']}.srt"))
                else:
                    used_paths[out_path] = 1

            s["output_path"] = out_path

            # Caminho do ficheiro traduzido (-pt.srt)
            if self.auto_translate_pt_var.get() and short_lang != "pt":
                pt_path = build_pt_translated_srt_path(
                    s["video_path"],
                    stream=s,
                    total_translated=selected_per_video.get(s["video_path"], 1),
                )
            else:
                pt_path = ""
            s["pt_output_path"] = pt_path

            sel_text = "☑ Sim" if s.get("selected") else "☐ Não"
            if not s.get("is_text", True):
                sel_text = "✗ Imagem"

            title_display = s["title"] or "(Sem título)"
            if s.get("is_sdh") and "sdh" not in title_display.lower():
                title_display += " [SDH]"

            self.tree.insert(
                "",
                tk.END,
                iid=str(idx),
                values=(
                    sel_text,
                    Path(s["video_path"]).name,
                    f"#0:{s['stream_index']}",
                    f"{s['lang']} ({short_lang})",
                    s["codec"].upper(),
                    title_display,
                    Path(out_path).name,
                    Path(pt_path).name if pt_path else "(N/A)",
                ),
            )

    def on_track_tree_click(self, event):
        region = self.tree.identify_region(event.x, event.y)
        if region != "cell":
            return
        col = self.tree.identify_column(event.x)
        if col == "#1":
            self.on_tree_double_click(event)

    def on_tree_double_click(self, event):
        item_id = self.tree.identify_row(event.y)
        if not item_id:
            return
        idx = int(item_id)
        stream = self.detected_streams[idx]
        if not stream.get("is_text", True):
            messagebox.showwarning(
                "Legenda em Formato de Imagem",
                f"A faixa #0:{stream['stream_index']} está no formato '{stream['codec']}' (baseado em imagens/bitmap) "
                "e não contém texto convertível diretamente para .SRT sem OCR.",
            )
            return
        stream["selected"] = not stream.get("selected", False)
        self.refresh_table_outputs()

    def start_extraction(self, auto_mode: bool = False):
        selected_videos = [v for v in self.folder_videos if v.get("selected")]
        if not selected_videos:
            if not auto_mode:
                messagebox.showinfo(
                    "Nenhum vídeo escolhido",
                    "Marque pelo menos um ficheiro de vídeo na lista da pasta (Secção 2).",
                )
            return

        selected_streams = [s for s in self.detected_streams if s.get("selected")]
        if not selected_streams:
            if not auto_mode:
                messagebox.showinfo(
                    "Nenhuma faixa selecionada",
                    "Selecione pelo menos uma faixa de legenda na tabela (Secção 4) ou ajuste os idiomas.",
                )
            return

        self.btn_extract.config(state=tk.DISABLED)
        self.status_badge.config(text="A extrair e traduzir legendas...", foreground="#d83b01")

        threading.Thread(
            target=self._run_extraction_worker,
            args=(selected_streams, auto_mode),
            daemon=True,
        ).start()

    def _run_extraction_worker(self, selected_streams: list[dict], auto_mode: bool):
        extracted = []
        errors = []
        strip_fmt = self.strip_html_tags_var.get()
        do_translate = self.auto_translate_pt_var.get()

        for s in selected_streams:
            vname = Path(s["video_path"]).name
            out_path = s["output_path"]
            # Se o ficheiro .srt já foi extraído anteriormente, reutiliza-o sem voltar a ler o vídeo!
            if os.path.exists(out_path) and os.path.getsize(out_path) > 0:
                self.after(
                    0,
                    self.log,
                    f"[1/2 EXTRAÇÃO] A reutilizar legenda já extraída: {Path(out_path).name}",
                )
            else:
                self.after(
                    0,
                    self.log,
                    f"[1/2 EXTRAÇÃO] A extrair faixa #0:{s['stream_index']} ({s['lang']} - {s['title']}) de '{vname}'...",
                )
                ok, result_msg = extract_subtitle_to_srt(
                    video_path=s["video_path"],
                    stream_index=s["stream_index"],
                    output_srt_path=out_path,
                    ffmpeg_exe=self.ffmpeg_exe,
                    strip_formatting=strip_fmt,
                )
                if not ok:
                    errors.append((out_path, result_msg))
                    self.after(0, self.log, f"  -> [ERRO] Falha ao extrair {Path(out_path).name}: {result_msg}")
                    continue
                self.after(0, self.log, f"  -> [OK] SRT Original limpo guardado em: {out_path}")

            extracted.append(out_path)

            short_lang = normalize_lang_code(s["lang"], s["title"])
            pt_out_path = s.get("pt_output_path")
            if do_translate and short_lang != "pt" and pt_out_path:
                self.after(
                    0,
                    self.log,
                    f"[2/2 TRADUÇÃO PT-PT] A traduzir para '{Path(pt_out_path).name}' (a converter pés->metros e a proteger nomes próprios)...",
                )

                def _prog(done_b, total_b):
                    self.after(
                        0,
                        lambda d=done_b, t=total_b: self.status_badge.config(
                            text=f"A traduzir para PT-PT ({d}/{t} lotes)...",
                            foreground="#0066cc",
                        ),
                    )

                t_ok, t_msg = translate_srt_file_to_pt(
                    input_srt_path=out_path,
                    output_srt_path=pt_out_path,
                    proper_nouns=self.proper_nouns,
                    progress_callback=_prog,
                )
                if t_ok:
                    extracted.append(pt_out_path)
                    self.after(0, self.log, f"  -> [SUCESSO] SRT Traduzido PT-PT guardado em: {pt_out_path}")
                else:
                    errors.append((pt_out_path, t_msg))
                    self.after(0, self.log, f"  -> [ERRO NA TRADUÇÃO] {t_msg}")

        def finish():
            self.btn_extract.config(state=tk.NORMAL)
            self.refresh_videos_tree()
            if extracted:
                self.last_extracted_files = extracted
                pt_files = [p for p in extracted if p.lower().endswith("-pt.srt")]
                orig_files = [p for p in extracted if not p.lower().endswith("-pt.srt")]
                if errors:
                    self.status_badge.config(
                        text=f"Parcial ({len(orig_files)} extraído(s), {len(pt_files)} traduzido(s), {len(errors)} erro(s))",
                        foreground="#d83b01",
                    )
                    if not auto_mode:
                        err_summary = "\n".join(f"• {Path(p).name}: {msg}" for p, msg in errors[:5])
                        messagebox.showwarning(
                            "Concluído com Erros na Tradução",
                            f"Extraídos: {len(orig_files)} | Traduzidos (-pt.srt): {len(pt_files)}\n\n"
                            f"Erros ocorridos ({len(errors)}):\n{err_summary}",
                        )
                else:
                    self.status_badge.config(
                        text=f"Concluído ({len(orig_files)} extraído(s), {len(pt_files)} traduzido(s) -pt.srt)",
                        foreground="#107c41",
                    )
                    self._show_srt_snippet(pt_files[-1] if pt_files else extracted[-1])
                    if not auto_mode:
                        messagebox.showinfo(
                            "Processo Concluído",
                            f"Extraídos: {len(orig_files)} ficheiro(s) .SRT\n"
                            f"Traduzidos (-pt.srt): {len(pt_files)} ficheiro(s)\n\n"
                            + "\n".join(f"• {Path(p).name}" for p in extracted[:20]),
                        )
            else:
                self.status_badge.config(text="Falha no processo", foreground="#d83b01")
                if errors and not auto_mode:
                    messagebox.showerror("Erro", errors[0][1])

        self.after(0, finish)

    def translate_extracted_srts_in_folder(self):
        """
        Procura na pasta escolhida todos os ficheiros .srt já extraídos (associados aos vídeos marcados
        ou todos os .srt da pasta que ainda não sejam -pt.srt) e traduz diretamente para -pt.srt.
        """
        folder = self.current_folder if os.path.isdir(self.current_folder) else os.getcwd()
        srt_to_translate: list[str] = []

        # 1. Verificar primeiro os vídeos selecionados na lista que já têm .en.srt ou .srt na pasta
        selected_videos = [v for v in self.folder_videos if v.get("selected")]
        for v in selected_videos:
            vp = Path(v["path"])
            cand_en = vp.parent / f"{vp.stem}.en.srt"
            cand_plain = vp.parent / f"{vp.stem}.srt"
            if cand_en.exists():
                srt_to_translate.append(str(cand_en))
            elif cand_plain.exists():
                srt_to_translate.append(str(cand_plain))

        # 2. Se não encontrou pelos vídeos selecionados, procura todos os .srt na pasta que não terminem em -pt.srt / .pt.srt
        if not srt_to_translate:
            for p in sorted(Path(folder).iterdir()):
                if p.is_file() and p.suffix.lower() == ".srt":
                    name_low = p.name.lower()
                    if not (name_low.endswith("-pt.srt") or name_low.endswith(".pt.srt")):
                        srt_to_translate.append(str(p))

        if not srt_to_translate:
            messagebox.showinfo(
                "Nenhum .SRT encontrado",
                f"Não foram encontrados ficheiros .SRT extraídos para traduzir na pasta:\n{folder}",
            )
            return

        self._translate_srt_list_async(srt_to_translate)

    def translate_existing_srt_dialog(self):
        initial_dir = self.current_folder if os.path.isdir(self.current_folder) else os.getcwd()
        srt_files = filedialog.askopenfilenames(
            title="Escolher Ficheiro(s) .SRT para Traduzir para Português (-pt.srt)",
            initialdir=initial_dir,
            filetypes=[("Legenda SubRip (.srt)", "*.srt"), ("Todos os ficheiros", "*.*")],
        )
        if not srt_files:
            return
        self._translate_srt_list_async(list(srt_files))

    def _translate_srt_list_async(self, srt_files: list[str]):
        self.btn_extract.config(state=tk.DISABLED)
        total_files = len(srt_files)
        self.log(f"\n[TRADUÇÃO EM LOTE] A iniciar tradução de {total_files} ficheiro(s) .SRT para Português (-pt.srt)...")

        def worker():
            translated = []
            errors = []
            for f_idx, srt_file in enumerate(srt_files, start=1):
                pt_out = build_pt_translated_srt_path(srt_file)
                self.after(
                    0,
                    self.log,
                    f"[{f_idx}/{total_files} TRADUÇÃO] '{Path(srt_file).name}' -> '{Path(pt_out).name}'...",
                )

                def _prog(done_b, total_b, fi=f_idx, tf=total_files):
                    self.after(
                        0,
                        lambda d=done_b, t=total_b: self.status_badge.config(
                            text=f"A traduzir ficheiro {fi}/{tf} ({d}/{t} lotes)...",
                            foreground="#0066cc",
                        ),
                    )

                ok, msg = translate_srt_file_to_pt(
                    input_srt_path=srt_file,
                    output_srt_path=pt_out,
                    proper_nouns=self.proper_nouns,
                    progress_callback=_prog,
                )
                if ok:
                    translated.append(pt_out)
                    self.after(0, self.log, f"  -> [SUCESSO] Guardado em: {pt_out}")
                else:
                    errors.append((pt_out, msg))
                    self.after(0, self.log, f"  -> [ERRO] {msg}")

            def done():
                self.btn_extract.config(state=tk.NORMAL)
                self.refresh_videos_tree()
                if translated:
                    self.last_extracted_files = translated
                    self.status_badge.config(
                        text=f"Tradução concluída ({len(translated)} ficheiro(s) -pt.srt)",
                        foreground="#107c41",
                    )
                    self._show_srt_snippet(translated[-1])
                    if errors:
                        err_txt = "\n".join(f"• {Path(p).name}: {m}" for p, m in errors[:5])
                        messagebox.showwarning(
                            "Tradução Concluída com Alguns Erros",
                            f"Traduzidos com sucesso: {len(translated)}\nErros: {len(errors)}\n\n{err_txt}",
                        )
                    else:
                        messagebox.showinfo(
                            "Tradução Concluída",
                            f"Foram traduzidos {len(translated)} ficheiro(s) para Português (-pt.srt):\n\n"
                            + "\n".join(f"• {Path(p).name}" for p in translated[:20]),
                        )
                else:
                    self.status_badge.config(text="Erro na tradução", foreground="#d83b01")
                    if errors:
                        messagebox.showerror("Erro na Tradução", errors[0][1])

            self.after(0, done)

        threading.Thread(target=worker, daemon=True).start()

    def _show_srt_snippet(self, srt_path: str):
        if not os.path.exists(srt_path):
            return
        try:
            with open(srt_path, "r", encoding="utf-8", errors="replace") as f:
                lines = [next(f) for _ in range(28)]
        except StopIteration:
            with open(srt_path, "r", encoding="utf-8", errors="replace") as f:
                lines = f.readlines()
        except Exception:
            return

        snippet = "".join(lines).strip()
        self.log(f"\n--- Pré-visualização de '{Path(srt_path).name}' ---")
        self.log(snippet)
        self.log("----------------------------------------------------------------------")

    def _get_focused_or_last_srt(self) -> str | None:
        if self.last_extracted_files:
            for f in reversed(self.last_extracted_files):
                if os.path.exists(f):
                    return f
        sel = self.tree.selection()
        if sel:
            idx = int(sel[0])
            pt_cand = self.detected_streams[idx].get("pt_output_path")
            if pt_cand and os.path.exists(pt_cand):
                return pt_cand
            cand = self.detected_streams[idx].get("output_path")
            if cand and os.path.exists(cand):
                return cand
        return None

    def preview_selected_srt(self):
        srt_path = self._get_focused_or_last_srt()
        if not srt_path:
            messagebox.showinfo(
                "Sem ficheiro .SRT",
                "Extraia primeiro as legendas ou selecione na tabela uma faixa já extraída.",
            )
            return

        win = tk.Toplevel(self)
        win.title(f"Pré-visualizar Legenda: {Path(srt_path).name}")
        win.geometry("760x540")

        top_bar = ttk.Frame(win, padding=8)
        top_bar.pack(fill=tk.X)
        ttk.Label(top_bar, text=srt_path, font=("Segoe UI", 9, "bold")).pack(side=tk.LEFT)

        txt = scrolledtext.ScrolledText(win, font=("Consolas", 10), wrap=tk.WORD)
        txt.pack(fill=tk.BOTH, expand=True, padx=8, pady=(0, 8))

        with open(srt_path, "r", encoding="utf-8", errors="replace") as f:
            txt.insert(tk.END, f.read())
        txt.config(state=tk.DISABLED)

    def save_copy_as(self):
        srt_path = self._get_focused_or_last_srt()
        if not srt_path:
            messagebox.showinfo(
                "Sem ficheiro .SRT",
                "Extraia primeiro as legendas antes de guardar/transferir uma cópia.",
            )
            return

        dest = filedialog.asksaveasfilename(
            title="Guardar / Transferir Legenda .SRT Como",
            initialdir=str(Path(srt_path).parent),
            initialfile=Path(srt_path).name,
            defaultextension=".srt",
            filetypes=[("Legenda SubRip (.srt)", "*.srt"), ("Todos os ficheiros", "*.*")],
        )
        if dest:
            shutil.copy2(srt_path, dest)
            self.log(f"[CÓPIA GUARDADA] Ficheiro transferido para: {dest}")
            messagebox.showinfo("Guardado com sucesso", f"Legenda guardada em:\n{dest}")

    def open_video_folder(self):
        folder = self.current_folder if os.path.isdir(self.current_folder) else os.getcwd()
        if sys.platform == "win32":
            os.startfile(folder)


def run_cli(args: list[str]):
    """Modo de linha de comandos: aceita pasta(s) ou ficheiro(s), extrai a legenda para .srt e traduz para -pt.srt."""
    ffmpeg_exe = get_ffmpeg_binary()
    expanded_paths: list[str] = []
    for arg in args:
        if os.path.isdir(arg):
            for p in sorted(Path(arg).iterdir()):
                if p.is_file() and p.suffix.lower() in VIDEO_EXTENSIONS:
                    expanded_paths.append(str(p))
        else:
            expanded_paths.append(arg)

    for vpath in expanded_paths:
        if not os.path.exists(vpath):
            print(f"[ERRO] Ficheiro não encontrado: {vpath}")
            continue

        if vpath.lower().endswith(".srt"):
            pt_out = build_pt_translated_srt_path(vpath)
            print(f"[TRADUÇÃO] A traduzir '{vpath}' -> '{pt_out}'...")
            ok, msg = translate_srt_file_to_pt(vpath, pt_out)
            if ok:
                print(f"[OK] Traduzido: {msg}")
            else:
                print(f"[ERRO] {msg}")
            continue

        streams = probe_subtitle_streams(vpath, ffmpeg_exe)
        if not streams:
            print(f"[INFO] Sem legendas embebidas em: {vpath}")
            continue

        target_langs = {"pt", "en"}
        selected = []
        for s in streams:
            short_lang = normalize_lang_code(s["lang"], s["title"])
            if not s["is_text"] or short_lang not in target_langs:
                continue
            if s["is_sdh"]:
                has_normal = any(
                    normalize_lang_code(o["lang"], o["title"]) == short_lang
                    and not o["is_sdh"]
                    and not o["is_forced"]
                    and o["is_text"]
                    for o in streams
                )
                if has_normal:
                    continue
            selected.append(s)

        for s in selected:
            out_srt = build_output_srt_path(vpath, s, total_for_same_lang=len(selected), include_lang_suffix=True)
            ok, msg = extract_subtitle_to_srt(vpath, s["stream_index"], out_srt, ffmpeg_exe)
            if ok:
                print(f"[OK] Extraído: {msg}")
                short_lang = normalize_lang_code(s["lang"], s["title"])
                if short_lang != "pt":
                    pt_out = build_pt_translated_srt_path(vpath, stream=s, total_translated=len(selected))
                    print(f"[TRADUÇÃO] A gerar legenda em Português (PT-PT): {pt_out} ...")
                    t_ok, t_msg = translate_srt_file_to_pt(out_srt, pt_out)
                    if t_ok:
                        print(f"[OK] Traduzido: {t_msg}")
                    else:
                        print(f"[ERRO TRADUÇÃO] {t_msg}")
            else:
                print(f"[ERRO] {msg}")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] != "--gui":
        run_cli(sys.argv[1:])
    else:
        app = SubtitleExtractorApp()
        app.mainloop()
