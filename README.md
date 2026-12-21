<div align="center">

# ethica-lean

**A Readable Philosophy Book Verified by Machine (Lean 4)**  
*No symbolic notation required to read · Expand any section to inspect its zero-`sorry` Lean 4 proof*

**English** | [简体中文](README.zh-CN.md) | **[Read the Book (EN)](book/en/FULL_BOOK.md)** | **[一页通读中文书](book/zh/FULL_BOOK.md)** | [Dependency Blueprint](book/BLUEPRINT.md)

</div>

---

## Start Reading (No Math or Code Needed)

Philosophy should be clear enough for any curious reader to enjoy, yet rigorous enough that a computer can check every single step.

In **ethica-lean**, every chapter is compiled directly from Lean 4 sources into **two layers**:
- **Main text (visible to everyone)**: Plain prose, everyday examples, and zero logical symbols—read it like a short philosophical book.
- **Verification card (collapsed under each section)**: Click to reveal the formal logical statement, live `#print axioms` audit, and zero-`sorry` Lean 4 proof.

| Volume | The Question It Answers | Read Now |
| :--- | :--- | :--- |
| **Vol. 0** | **Basic Concepts & Notation** — Possible worlds, propositions (`p v`), closeness, reflexivity, transitivity, and modal operators. | [English](book/en/vol0-foundations.md) · [中文](book/zh/vol0-foundations.md) |
| **Vol. I** | **What Does It Mean to Truly Know?** — From a stopped clock to reliable knowledge, humility, and honest evidence. | [English](book/en/vol1-epistemology.md) · [中文](book/zh/vol1-epistemology.md) |
| **Vol. II** | **What Makes One World Better Than Another?** — Why dignity cannot be traded for majority pleasure, and how ethics guides repair after mistakes. | [English](book/en/vol2-ethics.md) · [中文](book/zh/vol2-ethics.md) |
| **Vol. III** | **How Should We Act When We Cannot Be Certain?** — Precaution under risk, accountability for willful ignorance, and why honest dialogue sharpens truth. | [English](book/en/vol3-epistemic-ethics.md) · [中文](book/zh/vol3-epistemic-ethics.md) |
| **Appendix** | **Seven Classic Traps in the History of Philosophy** — Gettier, Fitch, Williamson, Hume, Chisholm, Parfit, and Kant verified by machine. | [English](book/en/appendix-audits.md) · [中文](book/zh/appendix-audits.md) |

Want to read straight through? Open **[`book/en/FULL_BOOK.md`](book/en/FULL_BOOK.md)** or inspect the visual dependency graph in **[`book/BLUEPRINT.md`](book/BLUEPRINT.md)**.

---

## How the Single-Source Pipeline Works

Inspired by Spinoza's *Ethica, ordine geometrico demonstrata*, every proposition lives in pure Lean 4 (`Ethica/`, zero external dependencies) alongside its bilingual narrative. Running `python3 scripts/build_book.py`:

1. Verifies every Lean declaration with `lake env lean` and extracts `#print axioms`.
2. Rejects any `sorryAx` immediately—no unproved claim can enter the book.
3. Compiles the English and Chinese chapters, single-page books, and Mermaid dependency DAG automatically.

---

## Local Build & Verification

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.37.1`) and Python 3.

```bash
# 1. Verify all Lean 4 proofs (zero sorry)
lake build

# 2. Audit axioms and regenerate readable bilingual books + blueprint
python3 scripts/build_book.py

# 3. CI drift check (verify prose books match Lean sources)
python3 scripts/build_book.py --check
```

---

## Repository Layout

```text
book/
├── en/                # Readable English book (FULL_BOOK.md + chapters)
├── zh/                # Readable Chinese book (FULL_BOOK.md + chapters)
└── BLUEPRINT.md       # Mermaid dependency graph & live axiom audit table
Ethica/
├── Core/              # Kripke modal semantics & verification primitives
├── Epistemology/      # Multi-agent S5 knowledge, KD45 belief, Common Knowledge
├── Ethics/            # Standard Deontic Logic (SDL) & Ross's Paradox
├── System/            # Volumes I–III: The constructive philosophical system
└── Audits/            # Appendix: Seven historical thought experiments
scripts/
└── build_book.py      # Lean-to-book compiler & CI verifier
```
