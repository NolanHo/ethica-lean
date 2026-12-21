#!/usr/bin/env python3
"""
Literate Formal Philosophy Compiler (`scripts/build_book.py`)
=============================================================
Single Source of Truth: Lean 4 files under `Ethica/`.

Two-layer readability design:
  - Main prose (visible to everyone): zero logical symbols, zero code identifiers—
    just a crisp thesis, an everyday example, and plain-language reasoning.
  - Verification card (collapsible): formal statement, live `#print axioms` audit,
    dependency chain, and Lean 4 source proof.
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
        "0",
        "vol0-foundations.md",
        "第零卷：开始之前——全书的基本概念与记号",
        "Volume 0: Before We Begin — Basic Concepts & Notation",
        "就像《几何原本》开篇先界定什么是点、线、面一样，这一卷用四小节日常语言讲清全书底层反复用到的四个基本工具：什么是“可能世界”、什么是“相近关系”与“自反性”、为什么现实感官常不满足“传递性”，以及怎样表达“一切相关处境下都成立”。读完这四小节，后文所有折叠卡片里的形式化表述都会一目了然。",
        "Just as Euclid begins by defining points and lines, four short sections explain the four building blocks used throughout this book: possible worlds and propositions, closeness and reflexivity, why human perception breaks transitivity, and universal vs. existential modalities.",
    ),
    (
        "I",
        "vol1-epistemology.md",
        "第一卷：我们凭什么说自己“知道”？",
        "Volume I: What Does It Mean to Truly Know?",
        "从一块停摆的钟说起：为什么“恰好猜对”不算知识？如果人永远无法保证自己绝不出错，我们又该如何稳步接近真相？这一卷不靠空泛口号，而是用四步清晰的推理，把“可靠知识”“认知谦逊”和“证据成长”搭成一个站得住脚的起点。",
        "Starting from a stopped clock: why doesn't a lucky guess count as knowledge? If finite minds can never guarantee infallibility, how do we steadily approach truth? Four clear steps build a grounded account of reliable knowledge, humility, and evidence.",
    ),
    (
        "II",
        "vol2-ethics.md",
        "第二卷：怎样的世界才算“更好”？",
        "Volume II: What Makes One World Better Than Another?",
        "事实不能自动决定对错，所以我们坦诚地把两条基本价值摆在桌面：每个人的基本尊严不可牺牲，生命的充实质量不能被廉价的数量稀释。在这一卷里，你会看到这两条朴素原则如何堵住功利主义最危险的漏洞，并在人类犯错后依然给出可行的补救方向。",
        "Facts alone cannot settle right from wrong, so we place two foundational values in the open: no individual's dignity may be traded away, and genuine flourishing cannot be diluted by sheer headcount. See how these rules block utilitarian traps and keep moral repair coherent after mistakes.",
    ),
    (
        "III",
        "vol3-epistemic-ethics.md",
        "第三卷：看不清未来时，人该怎么负责任地行动？",
        "Volume III: How Should We Act When We Cannot Be Certain?",
        "现实世界里，我们几乎总是在信息不全的时候做决定。当第一卷的“有限认知”遇上第二卷的“尊严底线”，三条极富现实力量的结论自然浮现：面对严重风险时的谨慎、对“故意装不知道”的追责，以及为什么诚实对话比单打独斗更接近真相。",
        "In real life we almost always act under incomplete information. When Volume I's bounded knowledge meets Volume II's dignity boundary, three practical laws follow: precaution under severe risk, accountability for willful ignorance, and why honest dialogue brings us closer to truth.",
    ),
    (
        "A",
        "appendix-audits.md",
        "附录：历史上七个著名的思想陷阱",
        "Appendix: Seven Classic Traps in the History of Philosophy",
        "为什么要建立前面三卷的体系？因为过去两千多年里，许多听起来天经地义的哲学直觉，一经严格检验就会崩塌。这里收录了七个最经典的历史思想实验——从停摆的钟到休谟的“是与应当”，再到康德的虚假承诺——它们正是前面三卷的出发点。",
        "Why build the system in Volumes I–III? Because across two millennia, several seemingly obvious intuitions break down under rigorous inspection. These seven classic thought experiments—from Gettier's clock to Hume's gap and Kant's false promise—motivate every design choice above.",
    ),
]

KIND_META = {
    "axiom": ("出发点", "Starting Principle"),
    "definition": ("核心概念", "Core Concept"),
    "theorem": ("推论", "Conclusion"),
    "refutation": ("反例检验", "Counterexample"),
    "tension": ("悖论警示", "Paradox"),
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
    thesis_zh: str
    thesis_en: str
    prose_zh: str
    prose_en: str
    formal_zh: str
    formal_en: str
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
        "title_zh", "title_en",
        "thesis_zh", "thesis_en",
        "prose_zh", "prose_en",
        "formal_zh", "formal_en",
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
        thesis_zh=data["thesis_zh"],
        thesis_en=data["thesis_en"],
        prose_zh=data["prose_zh"],
        prose_en=data["prose_en"],
        formal_zh=data["formal_zh"],
        formal_en=data["formal_en"],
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
        return "显式公理 / 概念定义（已通过 Lean 4 类型检查）" if lang == "zh" else "Explicit axiom/definition (Lean 4 type-checked)"
    if not e.axioms:
        return "纯构造性证明（零经典公理、零 sorry）" if lang == "zh" else "Purely constructive (zero classical axioms, zero sorry)"
    ax_str = ", ".join(f"`{a}`" for a in e.axioms)
    return f"依赖 Lean 标准公理：{ax_str}（零 sorry）" if lang == "zh" else f"Depends on Lean axioms: {ax_str} (zero sorry)"


def render_entry_block(e: Entry, lang: str, rel_prefix: str = "../..") -> List[str]:
    k_zh, k_en = KIND_META.get(e.kind, (e.kind, e.kind))
    k_label = k_zh if lang == "zh" else k_en
    etitle = e.title_zh if lang == "zh" else e.title_en
    ethesis = e.thesis_zh if lang == "zh" else e.thesis_en
    eprose = e.prose_zh if lang == "zh" else e.prose_en
    eformal = e.formal_zh if lang == "zh" else e.formal_en
    deps_str = ", ".join(f"`{d}`" for d in e.depends) if e.depends else ("无（起点）" if lang == "zh" else "None (foundational)")
    ax_badge = format_axioms_badge(e, lang)

    out: List[str] = []
    out.append(f"## {e.id} · {etitle}")
    out.append("")
    out.append(f"> **{ethesis}**")
    out.append("")
    out.append(eprose)
    out.append("")
    summary = (
        f"查看形式化陈述与 Lean 4 机检证明（{k_label} · 零 sorry）"
        if lang == "zh"
        else f"Inspect formal statement & Lean 4 proof ({k_label} · 0 sorry)"
    )
    out.append("<details>")
    out.append(f"<summary>{summary}</summary>")
    out.append("")
    out.append(f"- **{'形式化陈述' if lang == 'zh' else 'Formal Statement'}**：{eformal}")
    out.append(f"- **{'Lean 标识符' if lang == 'zh' else 'Lean Identifier'}**：`{e.lean_name}`")
    out.append(f"- **{'逻辑前置依赖' if lang == 'zh' else 'Logical Dependencies'}**：{deps_str}")
    out.append(f"- **{'公理审计' if lang == 'zh' else 'Axiom Audit'}**：{ax_badge}")
    out.append(f"- **{'源码位置' if lang == 'zh' else 'Source'}**：[`{e.rel_path}#L{e.line_no}`]({rel_prefix}/{e.rel_path}#L{e.line_no})")
    if e.code_snippet:
        out.append("")
        out.append("```lean")
        out.append(e.code_snippet)
        out.append("```")
    out.append("</details>")
    out.append("")
    return out


def render_volume(vol_meta: Tuple[str, str, str, str, str, str], entries: List[Entry], lang: str) -> str:
    _, _, title_zh, title_en, intro_zh, intro_en = vol_meta
    title = title_zh if lang == "zh" else title_en
    intro = intro_zh if lang == "zh" else intro_en

    out: List[str] = [
        "<!-- AUTO-GENERATED by scripts/build_book.py from Ethica/*.lean — DO NOT EDIT DIRECTLY -->",
        "",
        f"# {title}",
        "",
        intro,
        "",
        "---",
        "",
    ]

    for e in entries:
        out.extend(render_entry_block(e, lang, rel_prefix="../.."))

    nav_back = (
        "[← 返回中文目录](README.md) · [一页通读全书](FULL_BOOK.md) · [查看全体系依赖蓝图](../BLUEPRINT.md)"
        if lang == "zh"
        else "[← Back to Table of Contents](README.md) · [Read Complete Book](FULL_BOOK.md) · [View System Blueprint](../BLUEPRINT.md)"
    )
    out.append("---")
    out.append(nav_back)
    out.append("")
    return "\n".join(out)


def render_full_book(by_vol: Dict[str, List[Entry]], lang: str) -> str:
    if lang == "zh":
        out = [
            "<!-- AUTO-GENERATED by scripts/build_book.py -->",
            "",
            "# Ethica：一本写给普通人读、并由计算机验证的哲学小书",
            "",
            "你不需要懂任何数学符号或编程语言就能读完这本书。正文只讲清日常语言里能听懂的道理；如果你对某一条结论的严密性产生怀疑，随时可以点开它下方的折叠卡片，查看零 `sorry` 的 Lean 4 机器证明。",
            "",
            "[分卷目录](README.md) · [English Complete Book](../en/FULL_BOOK.md) · [全体系依赖蓝图](../BLUEPRINT.md)",
            "",
            "---",
            "",
        ]
    else:
        out = [
            "<!-- AUTO-GENERATED by scripts/build_book.py -->",
            "",
            "# Ethica: A Readable Philosophy Book Verified by Machine",
            "",
            "No logic notation or programming background is required to read this book. Every section is written in plain prose; whenever you want to inspect the deductive skeleton, expand the verification card underneath to see the zero-`sorry` Lean 4 proof.",
            "",
            "[Chapter Index](README.md) · [中文通读版](../zh/FULL_BOOK.md) · [System Blueprint](../BLUEPRINT.md)",
            "",
            "---",
            "",
        ]

    for vmeta in VOLUMES:
        vid, _, title_zh, title_en, intro_zh, intro_en = vmeta
        out.append(f"# {title_zh if lang == 'zh' else title_en}")
        out.append("")
        out.append(intro_zh if lang == "zh" else intro_en)
        out.append("")
        for e in by_vol.get(vid, []):
            out.extend(render_entry_block(e, lang, rel_prefix="../.."))
        out.append("---")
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
            "# Ethica（中文可读版）",
            "",
            "> **阅读提示**：全书正文采用零符号日常语言编写，像一本哲学小册子一样从头读起即可；每条结论下方都折叠着对应的 **Lean 4 机器证明与公理审计**，随时按需展开。",
            "",
            "**[一页通读全书](FULL_BOOK.md)** · [English Edition](../en/README.md) · [全体系依赖蓝图](../BLUEPRINT.md) · [返回首页](../../README.zh-CN.md)",
            "",
            "## 目录",
            "",
        ]
        for vid, fname, tzh, _, izh, _ in VOLUMES:
            cnt = len(by_vol.get(vid, []))
            lines.append(f"### [{tzh}]({fname})（{cnt} 节）")
            lines.append("")
            lines.append(izh)
            lines.append("")
            for e in by_vol.get(vid, []):
                lines.append(f"- **{e.id}** · [{e.title_zh}]({fname})")
            lines.append("")
    else:
        lines = [
            "<!-- AUTO-GENERATED by scripts/build_book.py -->",
            "",
            "# Ethica — Readable Philosophy Edition (English)",
            "",
            "> **How to read**: Every main section is written in plain prose with zero symbolic jargon. Expand any section's collapsible card to inspect the exact **Lean 4 proof and axiom audit**.",
            "",
            "**[Read the Complete Book on One Page](FULL_BOOK.md)** · [简体中文版](../zh/README.md) · [System Blueprint](../BLUEPRINT.md) · [Repository Home](../../README.md)",
            "",
            "## Table of Contents",
            "",
        ]
        for vid, fname, _, ten, _, ien in VOLUMES:
            cnt = len(by_vol.get(vid, []))
            lines.append(f"### [{ten}]({fname}) ({cnt} sections)")
            lines.append("")
            lines.append(ien)
            lines.append("")
            for e in by_vol.get(vid, []):
                lines.append(f"- **{e.id}** · [{e.title_en}]({fname})")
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
        "0": 'subgraph VOL0["Vol. 0: Basic Concepts & Notation"]',
        "A": 'subgraph AUD["Appendix: Historical Thought Experiments"]',
        "I": 'subgraph VOL1["Vol. I: What Does It Mean to Know?"]',
        "II": 'subgraph VOL2["Vol. II: What Makes a World Better?"]',
        "III": 'subgraph VOL3["Vol. III: Responsible Action Under Uncertainty"]',
    }
    by_vol: Dict[str, List[Entry]] = {}
    for e in entries:
        by_vol.setdefault(e.volume, []).append(e)

    def node_id(eid: str) -> str:
        return "N_" + eid.replace(".", "_")

    for vid in ["0", "A", "I", "II", "III"]:
        if vid not in by_vol:
            continue
        lines.append(f"  {vol_names[vid]}")
        for e in by_vol[vid]:
            label = f"{e.id}: {e.title_zh}".replace('"', "'")
            lines.append(f'    {node_id(e.id)}["{label}"]')
        lines.append("  end")

    for e in entries:
        for dep in e.depends:
            lines.append(f"  {node_id(dep)} --> {node_id(e.id)}")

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
        _, k_en = KIND_META.get(e.kind, (e.kind, e.kind))
        if e.kind in ("axiom", "definition"):
            ax_cell = "Type-checked def/axiom"
        elif not e.axioms:
            ax_cell = "**Constructive (0 axioms)**"
        else:
            ax_cell = ", ".join(f"`{a}`" for a in e.axioms)
        lines.append(
            f"| **{e.id}** | {e.volume} | {k_en} | {e.title_zh}<br>_{e.title_en}_ | {ax_cell} | [`{Path(e.rel_path).name}#L{e.line_no}`](../{e.rel_path}#L{e.line_no}) |"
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
    outputs[BOOK_DIR / "zh" / "FULL_BOOK.md"] = render_full_book(by_vol, "zh")
    outputs[BOOK_DIR / "en" / "FULL_BOOK.md"] = render_full_book(by_vol, "en")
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
