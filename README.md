<div align="center">

# ethica-lean

**A Machine-Verified Constructive System of Philosophy in Lean 4**  
*Ethica, ordine geometrico demonstrata — Epistemology · Axiomatic Ethics · Epistemic Ethics*

**English** | [简体中文](README.zh-CN.md) | [Read the Treatise (EN)](book/en/README.md) | [阅读中文专著](book/zh/README.md) | [Dependency Blueprint](book/BLUEPRINT.md)

</div>

---

## Vision

Inspired by Spinoza's *Ethica, ordine geometrico demonstrata* and the Logical Atomist aspiration of Russell and Wittgenstein, **ethica-lean** is an attempt to build a **positive, axiomatic philosophical system** whose deductions are mechanically verified in **Lean 4 (Dependent Type Theory)**.

Historical refutations and paradoxes are included as our **Appendix (Historical Audits)**—clarifying where classical frameworks break down—while the core of the project is constructive: explicitly declaring our epistemic and normative axioms, and deriving their consequences without hidden premises or `sorry`.

> **Single Source of Truth, Dual Readability**  
> Philosophy should remain readable to humans in clear prose, yet fully auditable by machines.  
> Every definition, axiom, and theorem lives in Lean 4 (`Ethica/`) and is automatically compiled by [`scripts/build_book.py`](scripts/build_book.py) into **human-readable English and Chinese treatises** (`book/`) and a live **Mermaid dependency blueprint** (`book/BLUEPRINT.md`), backed by `#print axioms` verification.

---

## System Architecture

| Volume | Focus | Positive Core | Readable Chapter |
| :--- | :--- | :--- | :--- |
| **Vol. I** | **Fallibilist Epistemology** | Replaces fragile JTB with **Modal Safety** (`D1.1`), proving factivity (`E1.1`), exclusion of epistemic luck (`E1.2`), **Epistemic Humility** (`E1.3`), and truthful evidence expansion (`E1.4`). | [English](book/en/vol1-epistemology.md) · [中文](book/zh/vol1-epistemology.md) |
| **Vol. II** | **Axiomatic Dignity Ethics** | Respects Hume's Guillotine by declaring normative axioms explicitly (`A2.1`): lexicographic **Dignity & Flourishing ordering** (`D2.1`) blocks Parfit's Repugnant Conclusion (`M2.1`), protects minority dignity (`M2.2`), and guarantees coherent remedial duties after violation (`M2.3`). | [English](book/en/vol2-ethics.md) · [中文](book/zh/vol2-ethics.md) |
| **Vol. III** | **Epistemic Ethics (Synthesis)** | Unites fallibilist epistemology with dignity ethics: proves the **Precautionary Duty under Uncertainty** (`EM3.1`), **Willful Ignorance Is No Excuse** (`EM3.2`), and **Epistemic Synergy of Honest Dialogue** (`EM3.3`). | [English](book/en/vol3-epistemic-ethics.md) · [中文](book/zh/vol3-epistemic-ethics.md) |
| **Appendix** | **Historical Audits** | Machine-checked audits of **Gettier** (`A1`), **Fitch's Paradox** (`A2`), **Williamson's KK Refutation** (`A3`), **Hume's Guillotine** (`A4`), **Chisholm's Paradox** (`A5`), **Parfit** (`A6`), and **Kant's False Promise** (`A7`). | [English](book/en/appendix-audits.md) · [中文](book/zh/appendix-audits.md) |

See the complete Mermaid dependency graph and live `#print axioms` audit table in [`book/BLUEPRINT.md`](book/BLUEPRINT.md).

---

## Literate Formal Philosophy Workflow

1. **Formalize in Lean 4** under `Ethica/` with zero external library dependencies (pure Lean 4 core, fast incremental builds).
2. **Co-locate bilingual philosophical prose** in structured `@entry` blocks alongside each Lean axiom, definition, and theorem.
3. **Compile & Verify** via `python3 scripts/build_book.py`:
   - Invokes `lake env lean` to type-check every referenced declaration and inspect `#print axioms`.
   - Fails immediately if any `sorryAx` is detected.
   - Regenerates `book/en/`, `book/zh/`, and `book/BLUEPRINT.md` with collapsible Lean proof cards and direct source links.

---

## Quick Start

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.37.1`) and Python 3.

```bash
# 1. Build and verify all Lean 4 proofs (zero sorry)
lake build

# 2. Run live axiom audit & regenerate English/Chinese treatises + Mermaid blueprint
python3 scripts/build_book.py

# 3. CI drift check (ensure prose books match Lean sources)
python3 scripts/build_book.py --check
```

---

## Repository Layout

```text
Ethica/
├── Core/              # Kripke modal semantics (K/T/D/4/5 correspondence) & audit primitives
├── Epistemology/      # Multi-agent S5 knowledge, KD45 belief, Common Knowledge
├── Ethics/            # Standard Deontic Logic (SDL) & Ross's Paradox
├── System/            # Volumes I–III: The Constructive Philosophical System
└── Audits/            # Appendix: Machine-checked historical refutations & audits
book/
├── en/                # Auto-generated English philosophical treatise
├── zh/                # Auto-generated Chinese philosophical treatise
└── BLUEPRINT.md       # Auto-generated Mermaid dependency DAG & axiom audit ledger
scripts/
└── build_book.py      # Literate Formal Philosophy compiler & CI verifier
```
