#!/usr/bin/env python3
"""Source audit enforcing house prose, LaTeX, authorship, and figure rules."""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "paper_source"
SECTIONS = sorted((SRC / "sections").glob("*.tex"))
TABLES = sorted((SRC / "tables").glob("*.tex"))
TEX = [SRC / "main.tex", SRC / "main_anon.tex", SRC / "macros.tex", SRC / "numbers.tex", ROOT / "cover_letter.tex"]
TEX += SECTIONS + TABLES
PROSE = SECTIONS + TABLES + [ROOT / "cover_letter.tex"]

BANNED = [
    r"delv", r"leverag", r"seamless", r"robust", r"unlock", r"foster", r"elevate", r"vibrant", r"realm", r"testament",
    r"ever-evolving", r"crucial", r"navigat", r"tapestry", r"bustling", r"game-chang", r"cutting-edge", r"embark",
    r"pivotal", r"comprehensive", r"notabl", r"intricate", r"nuanced", r"landscape", r"underscor", r"showcas",
    r"highlights?", r"furthermore", r"moreover", r"in conclusion", r"important to note", r"worth noting",
    r"importantly", r"in essence", r"ultimately", r"honest", r"fundamental", r"genuine", r"truly", r"actually",
    r"plainly", r"clearly", r"somehow", r"very", r"quite", r"famously", r"remarkabl", r"structural", r"holds?",
    r"key(?!\s+breaking)", r"groundbreaking", r"revolutionary", r"unprecedented", r"stunning", r"paradigm",
    r"in this section", r"this paper asks", r"we report", r"not only", r"whether you", r"it is easy to see",
]
INTERNAL = [
    r"version\s+\d", r"\bv\d\b", r"audit notes", r"\bW\d{2}[_ ]?[A-Z]\d{2}",
    r"before submission", r"\bTODO\b", r"\bFIXME\b", r"companion report",
    r"\bdraft\b", r"\bwave\s?\d", r"to be set per", r"REF_[A-D]\b", r"FA_C\d",
]
PROPER = {
    "Lieb", "Marcus", "Schur", "Bregman", "Pate", "Maroti", "Mar\\'oti", "Br\\'egman", "Carlen", "Loss",
    "Shchesnovich", "Wanless", "McBee", "Lavi", "Sra", "Kunisky", "Huang", "Petkov",
    "Tubbenhauer", "Prabha", "Pattekar", "Peng", "Wu", "Zhang", "Chollet", "Euler", "Mascheroni",
    "Laguerre", "Gaussian", "Hermitian", "Bernoulli", "Bernstein", "Cauchy", "Schwarz",
    "Fourier", "Ky", "Fan", "Fano", "Python", "Zenodo", "GitHub", "MIT", "ORCID", "Poughkeepsie",
    "Remiza", "David", "Silver", "USA", "NY", "AST", "PSD", "DOI", "Theorem", "Corollary",
    "Lemma", "Proposition", "Table", "Figure", "Section", "Equation", "Theorem~", "Related",
    "Work", "Hexagon", "arXiv", "Yu", "Yi", "Minc", "Hadamard", "Clifford", "Weyl", "Fock",
    "Bargmann", "Husimi", "Goursat", "Klein", "Sylow", "Parseval", "Laplace", "H\\\"older",
    "Holder", "AM", "GM", "Riemann", "Boyer", "Ryser", "LDL", "DP", "DIAG", "PRIM", "POT", "AD",
}
AUTHOR_SNIPPET = r"""  \author{David H. Silver \\[3pt]
    {\normalsize Remiza, Poughkeepsie, NY, USA} \\[1pt]
    {\small \texttt{david@remiza.ai} \,\textperiodcentered\, ORCID 0000-0002-3071-304X}}"""


def strip_comments(text: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", text)


def strip_math(line: str) -> str:
    line = re.sub(r"\\\(.*?\\\)", " MATH ", line)
    return re.sub(r"\\\[.*?\\\]", " MATH ", line)


def strip_refs(line: str) -> str:
    line = re.sub(
        r"\\(?:label|[cC]ref|eqref|ref|cite[tp]?|input|includegraphics|texttt|file|url|bibliography\w*)(?:\[[^\]]*\])*\{[^}]*\}",
        " REF ",
        line,
    )
    return re.sub(r"\[(?:label|table-format)[^\]]*\]", " ", line)


def main() -> int:
    problems: list[str] = []
    add = lambda path, n, msg: problems.append(f"{path.relative_to(ROOT)}:{n}: {msg}")

    # Check non-tex public docs for internal IDs and local paths.
    for name in ("CLAIM.md", "README.md", "CITATION.cff", ".zenodo.json"):
        p = ROOT / name
        if not p.exists():
            continue
        txt = p.read_text(encoding="utf-8")
        for pat in (r"\bW\d{2}_[A-Z]\d{2}\b", r"/" + "Users/"):
            m = re.search(pat, txt)
            if m:
                problems.append(f"{name}: forbidden string {m.group(0)!r}")

    for path in TEX:
        if not path.exists():
            problems.append(f"missing tex file: {path.relative_to(ROOT)}")
            continue
        for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            line = strip_comments(raw) if path.name != "numbers.tex" else raw
            if "$" in line.replace("\\$", ""):
                add(path, n, "dollar-sign math")
            if "\u2014" in raw or "---" in line:
                add(path, n, "em-dash")
            if path.name == "numbers.tex" and "\\PH{" in raw:
                add(path, n, "unfilled placeholder")

    for path in PROSE + [SRC / "main.tex"]:
        if not path.exists():
            continue
        in_display = False
        in_body = path.name not in ("main.tex", "cover_letter.tex")
        for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            line = strip_comments(raw)
            if "\\begin{document}" in line:
                in_body = True
            low = strip_refs(line).lower()
            for pat in BANNED:
                if re.search(r"(?<![a-z\\])" + pat + r"(?![a-z])", low):
                    add(path, n, f"banned wording: {pat}")
                elif pat in ("delv", "leverag", "navigat", "notabl", "underscor", "showcas", "remarkabl") and re.search(r"(?<![a-z\\])" + pat, low):
                    add(path, n, f"banned wording: {pat}")
            for pat in INTERNAL:
                if re.search(pat, strip_refs(line), flags=re.I):
                    add(path, n, f"internal note: {pat}")
            if path in TABLES or not in_body or path.name == "main.tex":
                continue
            if line.strip().startswith(("\\[", "\\begin{equation", "\\begin{align")):
                in_display = True
            body = strip_refs(line)
            body = re.sub(r"(?:Theorem|Corollary|Lemma|Proposition|Section|Table|Figure|Python)~\d+(?:\.\d+)?", " LOCUS ", body)
            body = re.sub(r"-?\d+(?:\.\d+)?\s*(?:em|pt|in)\b|\d+(?:\.\d+)?\\textwidth|ORCID [0-9X-]+", " DIM ", body)
            body = re.sub(r"\b(?:19|20)\d\d\b", " YEAR ", body)
            body = re.sub(r"\\frac\{[^{}]+\}\{[^{}]+\}|10\^\{-?\d+\}", " FRAC ", body)
            if re.search(r"(?<![\w.])\d+\.\d+", body):
                add(path, n, "typed decimal; use a macro from numbers.tex")
            if path.parent.name != "paper_source" and path.name != "cover_letter.tex":
                # Allow exact rational constants inside displayed equations; flag long integers in prose text.
                prose_no_math = strip_math(body)
                if not in_display and re.search(r"\d{4,}|\d\{,\}\d", prose_no_math):
                    add(path, n, "typed long integer in prose; use a macro from numbers.tex")
            if line.strip().startswith(("\\]", "\\end{equation", "\\end{align")):
                in_display = False

    for path in SECTIONS:
        in_display = False
        for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            line = strip_comments(raw).strip()
            if line.startswith(("\\[", "\\begin{equation", "\\begin{align")):
                in_display = True
            if not in_display:
                plain = strip_math(strip_refs(line))
                plain = re.sub(r"\\(?:paragraph|emph|textbf|section\*?|subsection|item)\b(?:\[[^\]]*\])?(?:\{[^}]*\})?", " ", plain)
                if re.search(r"[a-z)}][.!?]\s+[A-Z\\]", plain) or re.search(r"MATH\s*[.!?]\s+[A-Z]", plain):
                    add(path, n, "more than one sentence on the line")
            if line.strip().startswith(("\\]", "\\end{equation", "\\end{align")):
                in_display = False
            m = re.match(r"\\(?:section\*?|subsection|paragraph)\{(.*)\}", re.sub(r"\\label\{[^}]*\}", "", line))
            if m:
                heading = strip_refs(strip_math(m.group(1))).replace("\\texorpdfstring", "")
                heading = re.sub(r"(?:Theorem|Corollary|Corollaries|Lemma|Proposition)~\s*REF", "LOCUS", heading)
                if ":" in heading:
                    add(path, n, "colon in heading")
                words = heading.split()
                for w in words[1:]:
                    w0 = re.sub(r"^[({[`\"']+|[)}\].,:;!?\"']+$", "", w)
                    if w0[:1].isupper() and w0 not in PROPER and w0.split("-")[0] not in PROPER and w0 not in ("MATH", "LOCUS", "REF") and not w0.startswith("\\"):
                        add(path, n, f"heading not in sentence case: {w0}")

    main_tex = (SRC / "main.tex").read_text(encoding="utf-8")
    title = re.search(r"\\title\{(.*)\}", main_tex).group(1)
    if ":" in title or "---" in title:
        problems.append("main.tex: teaser-colon title")
    if AUTHOR_SNIPPET not in main_tex or "\\date{}" not in main_tex:
        problems.append("main.tex: author block differs from AUTHORSHIP.md")
    if (SRC / "main_anon.tex").read_text(encoding="utf-8").strip().splitlines()[-1] != "\\def\\anon{}\\input{main}":
        problems.append("main_anon.tex: must be \\def\\anon{}\\input{main}")

    decl = (SRC / "sections" / "08_declarations.tex").read_text(encoding="utf-8")
    guarded = decl.split("\\ifdefined\\anon")[-1]
    for sentence in ("The author received no funding for this work.", "The author declares no competing interests."):
        if sentence not in guarded or sentence in decl.split("\\ifdefined\\anon")[0]:
            problems.append(f"08_declarations.tex: missing or unguarded: {sentence}")

    all_text = "".join(strip_comments(p.read_text(encoding="utf-8")) for p in SECTIONS + TABLES)
    if re.search(r"\\cite\{", all_text):
        problems.append("bare \\cite; use \\citet or \\citep")
    if "\\hline" in all_text or re.search(r"\\begin\{tabular\}\{[^}]*\|", all_text):
        problems.append("table with \\hline or vertical rule")
    for spec in re.findall(r"\\begin\{(?:figure|table)\}(\[[^\]]*\])?", all_text):
        if spec != "[tbp]":
            problems.append(f"float placement {spec or 'missing'}; use [tbp]")

    labels = set(re.findall(r"\\label\{((?:fig|tab|thm|cor|lem|prop|rem|sec|eq):[^}]*)\}", all_text))
    refs = set()
    for group in re.findall(r"\\(?:[cC]ref|eqref|ref)\{([^}]*)\}", all_text):
        refs |= {k.strip() for k in group.split(",")}
    for key in sorted(refs - labels):
        problems.append(f"reference to undefined label {key}")
    for key in sorted(k for k in labels - refs if k.startswith(("fig:", "tab:"))):
        problems.append(f"float {key} is never referenced")

    numbers = (SRC / "numbers.tex").read_text(encoding="utf-8")
    defined = re.findall(r"\\newcommand\{\\([A-Za-z]+)\}", numbers)
    used_text = all_text + strip_comments((ROOT / "cover_letter.tex").read_text(encoding="utf-8"))
    for name in defined:
        if not re.search(r"\\" + name + r"(?![A-Za-z])", used_text):
            problems.append(f"numbers.tex: macro \\{name} is never used")
    for line in numbers.splitlines():
        if line.startswith("\\newcommand") and "% metrics.json: " not in line:
            problems.append(f"numbers.tex: macro without provenance comment: {line[:40]}")

    for path in sorted((ROOT / "analysis").glob("plot_*.py")):
        text = path.read_text(encoding="utf-8")
        if re.search(r"#[0-9A-Fa-f]{6}\b", text):
            problems.append(f"{path.name}: inline hex colour")
        if "rcParams" in text:
            problems.append(f"{path.name}: sets rcParams; use figstyle.py")
        if "fs.METRICS" not in text:
            problems.append(f"{path.name}: must read data/metrics.json via fs.METRICS")

    for path in [ROOT / "run_all.sh"] + sorted((ROOT / "analysis").rglob("*.py")) + TEX:
        if path.exists() and ("/" + "Users/") in path.read_text(encoding="utf-8"):
            problems.append(f"{path.relative_to(ROOT)}: absolute local path")

    if problems:
        for p in problems:
            print("PROBLEM", p)
        return 1
    print(f"SOURCE_AUDIT_OK {len(TEX)} tex files, {len(defined)} number macros, 0 problems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
