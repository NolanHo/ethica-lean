#!/usr/bin/env python3
"""
Literate Formal Philosophy Compiler (`scripts/build_book.py`)
=============================================================
Single Source of Truth: Lean 4 files under `Ethica/`.

1. Parses all `/- @entry ... @end -/` metadata blocks from Lean source files.
2. Runs `lake env lean --stdin` to machine-verify every referenced declaration
   (`#check` + `#print axioms`) and rejects any occurrence of `sorryAx`.
3. Compiles human-readable bilingual philosophical prose books (`book/zh/`, `book/en/`)
   with collapsible Lean verification cards, plus a full system dependency DAG
   in `book/BLUEPRINT.md`.
4. Supports `--check` for CI drift detection.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "Ethica"
BOOK_DIR = ROOT / "book"

ENTRY_BLOCK_RE = re.compile(r"/-\s*\n@entry\s*\n(.*?)\n@end\s*\n-/", re.DOTALL)

VOLUMES = [
    (
        "I",
        "vol1-epistemology.md",
        "第一卷：可错论认知哲学",
        "Volume I: Fallibilist Epistemology",
        "在吸收 Gettier、Fitch 与 Williamson 等历史反例的教训后，以模态安全条件重构知识，证明有限主体的认知谦逊与真实证据更新律。",
        "Responding to Gettier, Fitch, and Williamson, this volume rebuilds knowledge on Modal Safety, proving principled epistemic humility and truthful evidence growth.",
    ),
    (
        "II",
        "vol2-ethics.md",
        "第二卷：公理化尊严伦理学",
        "Volume II: Axiomatic Dignity Ethics",
        "遵循休谟铡刀的界限，显式声明尊严底线与繁荣门槛公理，以词典式规范排序阻断帕菲特厌恶结论，并以二元偏好序保障违约后的补救义务。",
        "Respecting Hume's Guillotine, this volume explicitly declares dignity and flourishing axioms that block Parfit's Repugnant Conclusion while preserving coherent remedial duties.",
    ),
    (
        "III",
        "vol3-epistemic-ethics.md",
        "第三卷：认知伦理学——不确定性下的责任行动",
        "Volume III: Epistemic Ethics — Responsible Action Under Uncertainty",
        "将第一卷的有限认知模型与第二卷的尊严底线约束融为一体，推导出不确定性下的谨慎原则、故意无知不可免责定理与理性对话的认知协同律。",
        "Synthesizing fallibilist epistemology and dignity ethics to prove precautionary duties under uncertainty, the culpability of willful ignorance, and the epistemic synergy of honest dialogue.",
    ),
    (
        "A",
        "appendix-audits.md",
        "附录：哲学史公理检验",
        "Appendix: Historical Audits",
        "以 Lean 4 对柏拉图 JTB、菲奇可知性悖论、KK 原理、休谟铡刀、齐硕姆悖论、帕菲特厌恶结论与康德普遍法则进行机械检验，阐明本体系公理选型的历史动因。",
        "Machine-checked audits of landmark arguments—Gettier, Fitch, Williamson, Hume, Chisholm, Parfit, and Kant—motivating the design choices of Volumes I–III.",
    ),
]

KIND_META = {
    "axiom": ("公理", "Axiom", "⚖️"),
    "definition": ("定义", "Definition", "📐"),
    "theorem": ("定理", "Theorem", "✅"),
    "refutation": ("反证", "Refutation", "🛡️"),
    "tension": ("公理张力", "Tension", "⚡"),
}


@dataclass
class Entry:
    id: str
    kind: str
    volume: str
    lean_name: str
    depends: List[str]
    title_zh: str
    title_en: str
    statement_zh: str
    statement_en: str
    commentary_zh: str
    commentary_en: str
    rel_path: str
    line_no: int
    code_snippet: str = ""
    axioms: List[str] = field(default_factory=list)
    verified: bool = False


def parse_entry_block(body: str, rel_path: str, line_no: int, snippet: str) -> Entry:
    data: Dict[str, str] = {}
    lines = body.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        m = re.match(r"^([a-zA-Z0-9_]+):\s*(.*)$", line)
        if not m:
            raise ValueError(f"{rel_path}:{line_no}: cannot parse metadata line: {line!r}")
        key, val = m.group(1), m.group(2).strip()
        if val == "|":
            block_lines: List[str] = []
            i += 1
            while i < len(lines):
                nxt = lines[i]
                if nxt.startswith("  ") or nxt.strip() == "":
                    block_lines.append(nxt[2:] if nxt.startswith("  ") else "")
                    i += 1
                else:
                    break
            data[key] = "\n".join(block_lines).strip()
        else:
            data[key] = val
            i += 1

    deps_raw = data.get("depends", "[]").strip()
    deps_inner = deps_raw.strip("[]").strip()
    deps = [d.strip() for d in deps_inner.split(",") if d.strip()] if deps_inner else []

    required = [
        "id", "kind", "volume", "lean_name",
        "title_zh", "title_en", "statement_zh", "statement_en",
        "commentary_zh", "commentary_en",
    ]
    for r in required:
        if r not in data:
            raise ValueError(f"{rel_path}:{line_no}: missing required key '{r}'")

    return Entry(
        id=data["id"],
        kind=data["kind"],
        volume=data["volume"],
        lean_name=data["lean_name"],
        depends=deps,
        title_zh=data["title_zh"],
        title_en=data["title_en"],
        statement_zh=data["statement_zh"],
        statement_en=data["statement_en"],
        commentary_zh=data["commentary_zh"],
        commentary_en=data["commentary_en"],
        rel_path=rel_path,
        line_no=line_no,
        code_snippet=snippet,
    )


def extract_snippet(text: str, start_idx: int, lean_name: str) -> str:
    short_name = lean_name.split(".")[-1]
    tail = text[start_idx:]
    decl_re = re.compile(
        rf"^(?:theorem|def|structure|inductive|abbrev)\s+{re.escape(short_name)}\b",
        re.MULTILINE,
    )
    m = decl_re.search(tail)
    if not m:
        return ""
    sub = tail[m.start():]
    lines = sub.splitlines()
    out: List[str] = []
    for idx, ln in enumerate(lines):
        if idx > 0 and (ln.startswith("/-") or ln.startswith("end ") or ln.startswith("section ")):
            break
        if idx > 0 and re.match(r"^(?:theorem|def|structure|inductive|abbrev)\s+", ln):
            break
        out.append(ln)
    return "\n".join(out).strip()


def load_entries() -> List[Entry]:
    entries: List[Entry] = []
    for path in sorted(SRC_DIR.rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        rel = path.relative_to(ROOT).as_posix()
        for m in ENTRY_BLOCK_RE.finditer(text):
            line_no = text[: m.start()].count("\n") + 1
            body = m.group(1)
            # Peek lean_name for snippet extraction
            nm = re.search(r"^lean_name:\s*(.+)$", body, re.MULTILINE)
            lean_name = nm.group(1).strip() if nm else ""
            snippet = extract_snippet(text, m.end(), lean_name) if lean_name else ""
            entries.append(parse_entry_block(body, rel, line_no, snippet))

    vol_order = {v[0]: idx for idx, v in enumerate(VOLUMES)}
    entries.sort(key=lambda e: (vol_order.get(e.volume, 99), e.id))
    return entries


def verify_with_lean(entries: List[Entry]) -> None:
    lines = ["import Ethica"]
    for e in entries:
        lines.append(f"#check @{e.lean_name}")
        if e.kind in ("theorem", "refutation", "tension"):
            lines.append(f"#print axioms {e.lean_name}")
    script = "\n".join(lines) + "\n"

    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=script,
        text=True,
        capture_output=True,
        cwd=ROOT,
        env=env,
    )
    if proc.returncode != 0:
        sys.stderr.write("Lean verification FAILED:\n")
        sys.stderr.write(proc.stdout + "\n" + proc.stderr + "\n")
        sys.exit(1)

    output = proc.stdout
    axioms_map: Dict[str, List[str]] = {}
    for ln in output.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln.strip())
        if m_none:
            axioms_map[m_none.group(1)] = []
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", ln.strip())
        if m_ax:
            axs = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
            axioms_map[m_ax.group(1)] = axs

    for e in entries:
        e.verified = True
        if e.lean_name in axioms_map:
            e.axioms = axioms_map[e.lean_name]
            if "sorryAx" in e.axioms:
                raise RuntimeError(f"Forbidden `sorryAx` detected in {e.id} ({e.lean_name})!")


def format_axioms_badge(e: Entry, lang: str) -> str:
    if e.kind in ("axiom", "definition"):
        return "显式形式定义 / 公理（已通过类型检查）" if lang == "zh" else "Explicit formal definition/axiom (type-checked)"
    if not e.axioms:
        return "纯构造性证明（零经典公理、零 sorry）" if lang == "zh" else "Purely constructive (zero classical axioms, zero sorry)"
    ax_str = ", ".join(f"`{a}`" for a in e.axioms)
    return f"依赖 Lean 标准公理：{ax_str}（零 sorry）" if lang == "zh" else f"Depends on Lean axioms: {ax_str} (zero sorry)"


def render_volume(vol_meta: Tuple[str, str, str, str, str, str], entries: List[Entry], lang: str) -> str:
    vol_id, _, title_zh, title_en, intro_zh, intro_en = vol_meta
    title = title_zh if lang == "zh" else title_en
    intro = intro_zh if lang == "zh" else intro_en

    out: List[str] = [
        f"<!-- AUTO-GENERATED by scripts/build_book.py from Ethica/*.lean — DO NOT EDIT DIRECTLY -->",
        "",
        f"# {title}",
        "",
        f"> {intro}",
        "",
        ("---" if lang == "zh" else "---"),
        "",
    ]

    for e in entries:
        k_zh, k_en, icon = KIND_META.get(e.kind, (e.kind, e.kind, "•"))
        k_label = k_zh if lang == "zh" else k_en
        etitle = e.title_zh if lang == "zh" else e.title_en
        estmt = e.statement_zh if lang == "zh" else e.statement_en
        ecomm = e.commentary_zh if lang == "zh" else e.commentary_en
        deps_str = ", ".join(f"`{d}`" for d in e.depends) if e.depends else ("无（基础节点）" if lang == "zh" else "None (foundational)")
        ax_badge = format_axioms_badge(e, lang)

        out.append(f"## {icon} {e.id} · {etitle}")
        out.append("")
        if lang == "zh":
            out.append(f"**【{k_label}】** {estmt}")
        else:
            out.append(f"**[{k_label}]** {estmt}")
        out.append("")
        out.append(ecomm)
        out.append("")
        summary = (
            f"✅ Lean 4 机检通过 · `{e.lean_name}` · 前置依赖：{deps_str}"
            if lang == "zh"
            else f"✅ Lean 4 Verified · `{e.lean_name}` · Depends on: {deps_str}"
        )
        out.append("<details>")
        out.append(f"<summary>{summary}</summary>")
        out.append("")
        out.append(f"- **{'公理审计' if lang == 'zh' else 'Axiom Audit'}**：{ax_badge}")
        out.append(f"- **{'源码位置' if lang == 'zh' else 'Source'}**：[`{e.rel_path}#L{e.line_no}`](../../{e.rel_path}#L{e.line_no})")
        if e.code_snippet:
            out.append("")
            out.append("```lean")
            out.append(e.code_snippet)
            out.append("```")
        out.append("</details>")
        out.append("")

    nav_back = "[← 返回中文目录](README.md) · [查看全体系依赖蓝图](../BLUEPRINT.md)" if lang == "zh" else "[← Back to English Table of Contents](README.md) · [View System Blueprint](../BLUEPRINT.md)"
    out.append("---")
    out.append(nav_back)
    out.append("")
    return "\n".join(out)


def render_book_index(entries: List[Entry], lang: str) -> str:
    by_vol: Dict[str, List[Entry]] = {v[0]: [] for v in VOLUMES}
    for e in entries:
        by_vol.setdefault(e.volume, []).append(e)

    if lang == "zh":
        lines = [
            "<!-- AUTO-GENERATED by scripts/build_book.py -->",
            "",
            "# Ethica（形式化哲学专著 · 中文版）",
            "",
            "> 本书由 Lean 4 形式化源码自动编译生成。正文以纯自然语言呈现哲学概念、公理取舍与核心命题；每一条结论背后均附有可展开的 **Lean 4 机检证明与公理审计卡片**。",
            "",
            "[English Edition](../en/README.md) · [全体系依赖蓝图 (Mermaid DAG)](../BLUEPRINT.md) · [返回仓库首页](../../README.zh-CN.md)",
            "",
            "## 目录",
            "",
        ]
        for vid, fname, tzh, _, izh, _ in VOLUMES:
            cnt = len(by_vol.get(vid, []))
            lines.append(f"### [{tzh}]({fname})（{cnt} 条机检节点）")
            lines.append("")
            lines.append(izh)
            lines.append("")
            for e in by_vol.get(vid, []):
                k_zh, _, icon = KIND_META.get(e.kind, (e.kind, e.kind, "•"))
                lines.append(f"- {icon} **{e.id}**（{k_zh}）：[{e.title_zh}]({fname})")
            lines.append("")
    else:
        lines = [
            "<!-- AUTO-GENERATED by scripts/build_book.py -->",
            "",
            "# Ethica — A Machine-Verified Philosophical Treatise (English Edition)",
            "",
            "> Auto-compiled from machine-checked Lean 4 sources. Read it as a self-contained philosophical treatise in plain prose; expand any proposition's verification card to inspect its Lean 4 proof and axiom audit.",
            "",
            "[简体中文版](../zh/README.md) · [System Dependency Blueprint (Mermaid DAG)](../BLUEPRINT.md) · [Repository Home](../../README.md)",
            "",
            "## Table of Contents",
            "",
        ]
        for vid, fname, _, ten, _, ien in VOLUMES:
            cnt = len(by_vol.get(vid, []))
            lines.append(f"### [{ten}]({fname}) ({cnt} verified nodes)")
            lines.append("")
            lines.append(ien)
            lines.append("")
            for e in by_vol.get(vid, []):
                _, k_en, icon = KIND_META.get(e.kind, (e.kind, e.kind, "•"))
                lines.append(f"- {icon} **{e.id}** ({k_en}): [{e.title_en}]({fname})")
            lines.append("")
    return "\n".join(lines)


def render_blueprint(entries: List[Entry]) -> str:
    lines = [
        "<!-- AUTO-GENERATED by scripts/build_book.py -->",
        "",
        "# System Dependency Blueprint & Axiom Audit Ledger",
        "# 全体系公理依赖蓝图与机检账本",
        "",
        "> Every node below is live-verified against Lean 4 (`lake env lean`) with **zero `sorry`**.",
        "",
        "## 1. Philosophical Architecture DAG (Mermaid)",
        "",
        "```mermaid",
        "flowchart TD",
    ]

    vol_names = {
        "A": 'subgraph AUD["Appendix: Historical Audits (Motivation)"]',
        "I": 'subgraph VOL1["Volume I: Fallibilist Epistemology"]',
        "II": 'subgraph VOL2["Volume II: Axiomatic Dignity Ethics"]',
        "III": 'subgraph VOL3["Volume III: Epistemic Ethics (Synthesis)"]',
    }
    by_vol: Dict[str, List[Entry]] = {}
    for e in entries:
        by_vol.setdefault(e.volume, []).append(e)

    def node_id(eid: str) -> str:
        return "N_" + eid.replace(".", "_")

    for vid in ["A", "I", "II", "III"]:
        if vid not in by_vol:
            continue
        lines.append(f"  {vol_names[vid]}")
        for e in by_vol[vid]:
            label = f"{e.id}: {e.title_zh}".replace('"', "'")
            lines.append(f'    {node_id(e.id)}["{label}"]')
        lines.append("  end")

    # Explicit deductive edges from `@entry depends`
    for e in entries:
        for dep in e.depends:
            lines.append(f"  {node_id(dep)} --> {node_id(e.id)}")

    # Motivational edges from historical audits to constructive axioms/definitions (dashed)
    motivational_links = [
        ("A1", "D1.1"),
        ("A2", "E1.3"),
        ("A3", "E1.3"),
        ("A4", "A2.1"),
        ("A5", "M2.3"),
        ("A6", "D2.1"),
    ]
    existing_ids = {e.id for e in entries}
    for src, dst in motivational_links:
        if src in existing_ids and dst in existing_ids:
            lines.append(f"  {node_id(src)} -. motivates .-> {node_id(dst)}")

    lines.extend([
        "```",
        "",
        "## 2. Machine-Checked Axiom Audit Ledger (零 `sorry` 核验账本)",
        "",
        "| ID | Volume | Kind | Title (ZH / EN) | Lean Axiom Footprint | Source |",
        "| :--- | :---: | :---: | :--- | :--- | :--- |",
    ])

    for e in entries:
        k_zh, k_en, icon = KIND_META.get(e.kind, (e.kind, e.kind, "•"))
        if e.kind in ("axiom", "definition"):
            ax_cell = "Type-checked def/axiom"
        elif not e.axioms:
            ax_cell = "**Constructive (0 axioms)**"
        else:
            ax_cell = ", ".join(f"`{a}`" for a in e.axioms)
        lines.append(
            f"| **{e.id}** | {e.volume} | {icon} {k_en} | {e.title_zh}<br>_{e.title_en}_ | {ax_cell} | [`{Path(e.rel_path).name}#L{e.line_no}`](../{e.rel_path}#L{e.line_no}) |"
        )

    lines.append("")
    return "\n".join(lines)


def write_or_check(files: Dict[Path, str], check_only: bool) -> None:
    drifted: List[Path] = []
    for path, content in files.items():
        if check_only:
            if not path.exists() or path.read_text(encoding="utf-8") != content:
                drifted.append(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
    if check_only and drifted:
        sys.stderr.write("Book files out of sync with Lean sources! Run `python3 scripts/build_book.py`:\n")
        for p in drifted:
            sys.stderr.write(f"  - {p.relative_to(ROOT)}\n")
        sys.exit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description="Compile Lean 4 philosophy sources into readable bilingual books.")
    parser.add_argument("--check", action="store_true", help="Verify generated books match Lean sources without writing.")
    args = parser.parse_args()

    entries = load_entries()
    print(f"[build_book] Parsed {len(entries)} @entry nodes from Ethica/")
    verify_with_lean(entries)
    print(f"[build_book] Lean 4 verification passed for all {len(entries)} nodes (0 sorry).")

    by_vol: Dict[str, List[Entry]] = {}
    for e in entries:
        by_vol.setdefault(e.volume, []).append(e)

    outputs: Dict[Path, str] = {}
    outputs[BOOK_DIR / "zh" / "README.md"] = render_book_index(entries, "zh")
    outputs[BOOK_DIR / "en" / "README.md"] = render_book_index(entries, "en")
    outputs[BOOK_DIR / "BLUEPRINT.md"] = render_blueprint(entries)

    for vmeta in VOLUMES:
        vid, fname = vmeta[0], vmeta[1]
        ventries = by_vol.get(vid, [])
        outputs[BOOK_DIR / "zh" / fname] = render_volume(vmeta, ventries, "zh")
        outputs[BOOK_DIR / "en" / fname] = render_volume(vmeta, ventries, "en")

    write_or_check(outputs, check_only=args.check)
    action = "Checked" if args.check else "Generated"
    print(f"[build_book] {action} {len(outputs)} markdown artifacts under book/.")


if __name__ == "__main__":
    main()
