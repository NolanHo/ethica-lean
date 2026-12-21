#!/usr/bin/env python3
"""
Literate Formal Philosophy Compiler (`scripts/build_book.py`)
=============================================================
Single Source of Truth: Lean 4 files under `Ethica/`.

Compiles structured `@entry` metadata from Lean 4 sources into:
  - Human-readable English and Chinese volumes & single-page books (`book/en/`, `book/zh/`)
  - System dependency blueprint & consistent-system comparison matrix (`book/BLUEPRINT.md`)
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
        "第零卷：基础概念与逻辑记号",
        "Volume 0: Basic Concepts & Notation",
        "在进入正式讨论之前，用四小节日常语言讲清全书反复使用的四个基本工具：世界状态与命题、相近关系与自反性、传递性为何常被现实感官打破，以及全称与存在视野。",
        "Before entering the main discussion, four short sections introduce the basic tools used throughout the book: world states and propositions, closeness and reflexivity, why real perception breaks transitivity, and universal vs. existential modalities.",
    ),
    (
        "I",
        "vol1-epistemology.md",
        "第一卷：我们如何认识世界？",
        "Volume I: How Do We Come to Know?",
        "从“相信”这个最朴素的起点出发，沿着哲学史的追问一路往前走：为什么延续两千年的 JTB 会在停摆的钟面前失效，又如何由此引出模态逻辑？接着，我们从理想化假设最多的模型出发，逐级放松不切实际的假设（无误差 S5 ⊂ 有限误差安全知识 ⊂ 概率置信度），并在这条递进链上推出四条核心认知定律：人人皆知不等于公共知识、克伦威尔法则、证据顺序无关律与科学预言证实律。",
        "Starting from bare belief and tracing why Plato's two-thousand-year JTB broke on a stopped clock—forcing the turn to modal logic—we then relax ideal assumptions one layer at a time (Ideal S5 ⊂ Fallibilist Safety ⊂ Graded Credence) and derive four substantive laws: Everyone Knows ≠ Common Knowledge, Cromwell's Rule, Order Invariance, and Confirmation of Risky Predictions.",
    ),
    (
        "II",
        "vol2-ethics.md",
        "第二卷：道德判断的结构与分歧",
        "Volume II: The Structure of Ethical Systems",
        "不预先替任何伦理学派站队。从“事实能否推出应当”出发，考察道德排序背后的四条基本分歧，顺着几个经典思想实验看清哪些愿望彼此冲突，最终呈现出三类各自逻辑自洽的伦理体系——后果主义、词典序约束与价值多元论——以及选择每一种体系必须承担的代价。",
        "Without endorsing any single ethical camp, we begin with the fact-value boundary, examine the four structural axes behind ethical disagreement, follow classic thought experiments where naive intuitions collide, and map three consistent ethical families—Consequentialism, Constraint Ethics, and Value Pluralism—along with each family's logical trade-off.",
    ),
    (
        "III",
        "vol3-epistemic-ethics.md",
        "第三卷：当有限的认知遇上道德抉择",
        "Volume III: When Bounded Knowledge Meets Ethical Choice",
        "保持对具体伦理学派的中立：无论你采纳第二卷中的哪一套自洽规范标准，只要放进有限认知主体的真实决策情境中，都会自然浮现三条跨体系成立的规律——不确定性下的风险不对称、“无力查明”与“故意不看”的界线，以及诚实交换信息的协同效应。",
        "Remaining neutral across Volume II's ethical families, this volume examines what follows whenever bounded agents act under any consistent acceptability standard: risk asymmetry under uncertainty, the line between unavoidable ignorance and looking away, and the epistemic value of honest information sharing.",
    ),
]

KIND_META = {
    "axiom": ("元公理", "Meta-Axiom"),
    "definition": ("基础定义", "Definition"),
    "theorem": ("推论 / 相容体系", "Theorem / Consistent System"),
    "refutation": ("反例检验", "Counterexample"),
    "tension": ("内在张力", "Inconsistency"),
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


def id_sort_key(eid: str) -> Tuple[int, ...]:
    return tuple(int(p) if p.isdigit() else 999 for p in eid.split("."))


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
    entries.sort(key=lambda e: (vol_order.get(e.volume, 99), id_sort_key(e.id), e.id))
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
                raise RuntimeError(f"Unproved declaration (`sorryAx`) detected in {e.id} ({e.lean_name})!")


def format_axioms_badge(e: Entry, lang: str) -> str:
    if e.kind in ("axiom", "definition"):
        return "基础定义（已通过 Lean 4 类型检查）" if lang == "zh" else "Foundational definition (Lean 4 type-checked)"
    if not e.axioms:
        return "纯构造性证明（不依赖经典公理）" if lang == "zh" else "Purely constructive (no classical axioms)"
    ax_str = ", ".join(f"`{a}`" for a in e.axioms)
    return f"依赖 Lean 标准公理：{ax_str}" if lang == "zh" else f"Depends on Lean axioms: {ax_str}"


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
    if "$" in ethesis:
        out.append(f"> {ethesis}")
    else:
        out.append(f"> **{ethesis}**")
    out.append("")
    out.append(eprose)
    out.append("")
    summary = (
        f"查看形式化陈述与 Lean 4 证明（{k_label}）"
        if lang == "zh"
        else f"Inspect formal statement & Lean 4 proof ({k_label})"
    )
    out.append("<details>")
    out.append(f"<summary>{summary}</summary>")
    out.append("")
    out.append(f"- **{'形式化陈述' if lang == 'zh' else 'Formal Statement'}**：{eformal}")
    out.append(f"- **{'Lean 标识符' if lang == 'zh' else 'Lean Identifier'}**：`{e.lean_name}`")
    out.append(f"- **{'逻辑前置依赖' if lang == 'zh' else 'Logical Dependencies'}**：{deps_str}")
    out.append(f"- **{'公理依赖' if lang == 'zh' else 'Axiom Dependencies'}**：{ax_badge}")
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
        "[← 返回中文目录](README.md) · [一页通读全书](FULL_BOOK.md) · [查看全体系蓝图](../BLUEPRINT.md)"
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
            "# Ethica：元认识论与元伦理学",
            "",
            "本书不预设单一哲学立场，而是从日常直觉与最中立的逻辑结构出发，沿着思想史的关键转折一路往前追问，看清哪些想法无法共存，又有哪些认知系统与伦理体系在逻辑上各自成立。阅读正文不需要数学符号或编程基础；如果想核查某条推演的严密性，点开每节下方的折叠栏即可查看对应的 Lean 4 证明。",
            "",
            "[分卷目录](README.md) · [English Complete Book](../en/FULL_BOOK.md) · [全体系蓝图与相容系统对照](../BLUEPRINT.md)",
            "",
            "---",
            "",
        ]
    else:
        out = [
            "<!-- AUTO-GENERATED by scripts/build_book.py -->",
            "",
            "# Ethica: Meta-Epistemology and Meta-Ethics",
            "",
            "Rather than selling a preconceived philosophical camp, this book starts from everyday intuitions and minimal neutral structures, follows the turning points where naive assumptions break down, and maps out the distinct consistent epistemic and ethical systems that remain. No logic notation is needed to read the main prose; expand any collapsible block to inspect its Lean 4 proof.",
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
            "# Ethica（中文版）",
            "",
            "> 本书不预先站队，而是沿着哲学史的追问一路推进，厘清逻辑上各自相容的认知系统与伦理体系。正文全部采用日常语言编写，每节下方可按需展开对应的 Lean 4 证明。",
            "",
            "**[一页通读全书](FULL_BOOK.md)** · [English Edition](../en/README.md) · [全体系蓝图与相容系统对照](../BLUEPRINT.md) · [返回首页](../../README.zh-CN.md)",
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
            "# Ethica (English Edition)",
            "",
            "> Starting from neutral structures and classic philosophical turning points, this book maps out the consistent epistemic and ethical systems that stand up to scrutiny. Every section is readable in plain prose, with collapsible Lean 4 proofs underneath.",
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
        "# System Dependency Blueprint & Consistent-System Map",
        "# 全体系演进蓝图与相容系统对照表",
        "",
        "> Every node below is verified against Lean 4 (`lake env lean`).",
        "",
        "## 1. Consistent System Classification Matrices",
        "",
        "### Volume I: Stepwise Relaxation of Epistemic Assumptions (`S5 ⊂ Safety ⊂ Credence`)",
        "",
        "| Layer | Ideal Assumption Relaxed | Strictly Contains | Substantive Theorems Derived |",
        "| :--- | :--- | :--- | :--- |",
        "| **Layer 1: Ideal S5 (`1.5`)** | Baseline (error-free partitions, binary knowledge) | — | **Everyone Knows ≠ Common Knowledge** (`1.5`) |",
        "| **Layer 2: Fallibilist Safety (`1.6`)** | Relaxes **transitivity** (allows perceptual margins of error) | Embeds every S5 frame (`1.6`) | Veridicality without unconditional KK; cognitive humility |",
        "| **Layer 3: Graded Credence (`1.7–1.10`)** | Relaxes **binary cutoffs** (introduces weighted credence) | Recovers binary certainty at credence = 1 (`1.7`) | **Cromwell's Rule** (`1.8`), **Order Invariance** (`1.9`), **Confirmation Boost** (`1.10`) |",
        "",
        "### Meta-Ethical Families (Volume II)",
        "",
        "| Family | Normative Consistency | Total Comparability | Unbounded Substitutability | Floor / Quality Protection | Exact Logical Cost |",
        "| :--- | :---: | :---: | :---: | :---: | :--- |",
        "| **M-I: Consequentialism (`2.7`)** | Yes | Yes | Yes | No | Must accept Repugnant Conclusion & minority trade-offs |",
        "| **M-II: Lexicographic Constraints (`2.8`)** | Yes | Tiered | No | Yes | Must accept sharp threshold cliffs; external thresholds |",
        "| **M-III: Value Pluralism (`2.9`)** | Yes | No (Partial Order) | No | Dimension-wise | Must accept genuinely incomparable tragic choices |",
        "",
        "## 2. Structural Dependency Graph (Mermaid)",
        "",
        "```mermaid",
        "flowchart TD",
    ]

    vol_names = {
        "0": 'subgraph VOL0["Vol. 0: Basic Concepts & Notation"]',
        "I": 'subgraph VOL1["Vol. I: How Do We Come to Know?"]',
        "II": 'subgraph VOL2["Vol. II: The Structure of Ethical Systems"]',
        "III": 'subgraph VOL3["Vol. III: Neutral Synthesis"]',
    }
    by_vol: Dict[str, List[Entry]] = {}
    for e in entries:
        by_vol.setdefault(e.volume, []).append(e)

    def node_id(eid: str) -> str:
        return "N_" + eid.replace(".", "_")

    for vid in ["0", "I", "II", "III"]:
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

    lines.extend([
        "```",
        "",
        "## 3. Verification & Axiom Ledger (验证与公理账本)",
        "",
        "| ID | Volume | Kind | Title (ZH / EN) | Lean Axiom Footprint | Source |",
        "| :--- | :---: | :---: | :--- | :--- | :--- |",
    ])

    for e in entries:
        _, k_en = KIND_META.get(e.kind, (e.kind, e.kind))
        if e.kind in ("axiom", "definition"):
            ax_cell = "Type-checked definition"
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
    print(f"[build_book] Lean 4 verification passed for all {len(entries)} nodes.")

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
