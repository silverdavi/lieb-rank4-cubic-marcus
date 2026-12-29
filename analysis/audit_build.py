#!/usr/bin/env python3
"""Build audit: checks compiled PDFs, LaTeX logs, anonymity, cover letter, and figures."""
from __future__ import annotations

import json
import re
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "paper_source"
IDENTIFYING = ["Silver", "David", "Remiza", "Poughkeepsie", "remiza.ai", "0000-0002-3071-304X"]
LOG_BAD = re.compile(
    r"^!|LaTeX Warning|Package \S+ Warning|Class \S+ Warning|LaTeX Font Warning|"
    r"Overfull|Underfull|[Uu]ndefined|multiply defined|Missing character|Rerun to get",
    re.M,
)


def run(*cmd: str) -> str:
    return subprocess.run(cmd, capture_output=True, text=True).stdout


def pdf_text(path: Path) -> str:
    return run("pdftotext", "-layout", str(path), "-")


def pdf_info(path: Path) -> dict[str, str]:
    info: dict[str, str] = {}
    for line in run("pdfinfo", str(path)).splitlines():
        k, _, v = line.partition(":")
        info[k.strip()] = v.strip()
    return info


def png_dpi(path: Path) -> int | None:
    data = path.read_bytes()
    i = data.find(b"pHYs")
    if i < 0:
        return None
    x, _, unit = struct.unpack(">IIB", data[i + 4:i + 13])
    return round(x * 0.0254) if unit == 1 else None


def first_citation_order(text: str, word: str) -> list[int]:
    seen: list[int] = []
    for m in re.finditer(word + r"s?\s+(\d+)(?!\s*[:.]\s|\d)", text):
        n = int(m.group(1))
        if n not in seen:
            seen.append(n)
    return seen


def main() -> int:
    problems: list[str] = []
    report: dict[str, object] = {}

    for folder, job in ((SRC, "main"), (SRC, "main_anon"), (ROOT, "cover_letter")):
        log_path = folder / f"{job}.log"
        if not log_path.exists():
            problems.append(f"{job}.log missing")
            continue
        log = log_path.read_text(errors="replace")
        hits = sorted(set(m.group(0) for m in LOG_BAD.finditer(log)))
        report[f"{job}_log_issues"] = len(LOG_BAD.findall(log))
        if hits:
            problems.append(f"{job}.log: {hits}")
        blg = folder / f"{job}.blg"
        if blg.exists():
            btxt = blg.read_text(errors="replace")
            if re.search(r"Warning--|error message|\(There (?:was|were) \d+ (?:warning|error)", btxt):
                problems.append(f"{job}.blg: BibTeX warnings or errors")
        if not (folder / f"{job}.pdf").exists():
            problems.append(f"{job}.pdf missing")

    texts = {job: pdf_text(folder / f"{job}.pdf") for folder, job in ((SRC, "main"), (SRC, "main_anon"), (ROOT, "cover_letter"))}
    infos = {job: pdf_info(folder / f"{job}.pdf") for folder, job in ((SRC, "main"), (SRC, "main_anon"), (ROOT, "cover_letter"))}
    for job, text in texts.items():
        if "??" in text:
            problems.append(f"{job}.pdf: unresolved reference '??'")
        if "\u2014" in text:
            problems.append(f"{job}.pdf: em-dash in text")
        report[f"{job}_pages"] = int(infos[job].get("Pages", "0") or 0)

    anon = texts["main_anon"]
    leaks = {s: len(re.findall(re.escape(s), anon, flags=re.I)) for s in IDENTIFYING}
    report["anon_leaks"] = leaks
    if any(leaks.values()):
        problems.append(f"main_anon.pdf leaks: {leaks}")
    if infos["main_anon"].get("Author", ""):
        problems.append("main_anon.pdf: Author metadata not empty")
    for s in ("The author received no funding", "The author declares no competing interests"):
        if s in anon:
            problems.append("main_anon.pdf: declaration present in blind build")
        if s not in re.sub(r"\s+", " ", texts["main"]):
            problems.append(f"main.pdf: missing declaration '{s}'")
    named = re.sub(r"\s+", " ", texts["main"])
    for s in ("David H. Silver", "Remiza, Poughkeepsie, NY, USA", "david@remiza.ai", "ORCID 0000-0002-3071-304X"):
        if s not in named:
            problems.append(f"main.pdf: author block lacks '{s}'")

    for word in ("Figure", "Table"):
        order = first_citation_order(texts["main"], word)
        report[f"{word.lower()}_order"] = order
        if order != sorted(order) or not order:
            problems.append(f"main.pdf: {word.lower()}s not first cited in order: {order}")

    if report["cover_letter_pages"] != 1:
        problems.append(f"cover_letter.pdf has {report['cover_letter_pages']} pages (expected 1)")
    fonts = run("pdffonts", str(ROOT / "cover_letter.pdf"))
    if "Charter" not in fonts:
        problems.append("cover_letter.pdf: text face is not Charter")
    letter_log = (ROOT / "cover_letter.log").read_text(errors="replace").replace("\n", "")
    if "fig3_cubic_rank_regime.pdf" not in letter_log:
        problems.append("cover_letter.pdf: fig3_cubic_rank_regime.pdf not embedded")

    newest_input = (ROOT / "data" / "metrics.json").stat().st_mtime
    for name in ("fig1_closure_architecture", "fig2_rank4_margins", "fig3_cubic_rank_regime", "fig4_cubic_certificates"):
        pdf, png = ROOT / "figures" / f"{name}.pdf", ROOT / "figures" / f"{name}.png"
        if not (pdf.exists() and png.exists()):
            problems.append(f"{name}: .pdf or .png missing")
            continue
        dpi = png_dpi(png)
        if dpi != 300:
            problems.append(f"{name}.png: {dpi} dpi (expected 300)")
        if min(pdf.stat().st_mtime, png.stat().st_mtime) < newest_input:
            problems.append(f"{name}: older than data/metrics.json")
        if f"{name}.pdf" not in (SRC / "main.log").read_text(errors="replace").replace("\n", ""):
            problems.append(f"{name}.pdf not included in main.pdf")

    if problems:
        for p in problems:
            print("PROBLEM", p)
        return 1
    print(
        f"BUILD_AUDIT_OK main {report['main_pages']} pages, "
        f"main_anon {report['main_anon_pages']} pages, "
        f"cover_letter {report['cover_letter_pages']} page, 0 log issues, 0 leaks"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
