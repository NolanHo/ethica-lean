<div align="center">

# ethica-lean

**Meta-Epistemology and Meta-Ethics in Lean 4**  
*Eliminating inconsistent assumptions and classifying consistent philosophical systems*

**English** | [简体中文](README.zh-CN.md) | **[Read the Book (EN)](book/en/FULL_BOOK.md)** | **[阅读中文全书](book/zh/FULL_BOOK.md)** | [System Blueprint](book/BLUEPRINT.md)

</div>

---

## Method: Elimination Rather Than Preconceived Camps

Instead of endorsing a single philosophical doctrine upfront, **ethica-lean** works from minimal, neutral meta-structures:

1. Start from the simplest candidate assumption and test it from within.
2. Eliminate combinations that derive internal contradictions or collapse.
3. Prove the consistency—and exact logical trade-off—of each distinct philosophical system that remains.

Every section is compiled from Lean 4 sources into two layers: plain prose readable without formal notation, and a collapsible verification block showing the formal statement, axiom dependencies, and Lean 4 proof.

---

## Structure

| Volume | Scope | Read |
| :--- | :--- | :--- |
| **Vol. 0** | **Basic Concepts & Notation** — World states, propositions (`p v`), closeness, reflexivity, transitivity, and modal operators. | [English](book/en/vol0-foundations.md) · [中文](book/zh/vol0-foundations.md) |
| **Vol. I** | **Meta-Epistemology** — Eliminates pure belief, lucky true belief, JTB, and omniscient luminosity, branching into three consistent systems: **Ideal S5**, **Fallibilist Safety**, and **Graded Credence (Bayesian updating)**. | [English](book/en/vol1-epistemology.md) · [中文](book/zh/vol1-epistemology.md) |
| **Vol. II** | **Meta-Ethics** — Establishes the fact-value boundary, factors ethical orderings into independent axiom switches, rules out inconsistent bundles (SDL repair collapse, total/average aggregation paradoxes), and classifies three consistent families: **Consequentialism**, **Lexicographic Constraints**, and **Value Pluralism**. | [English](book/en/vol2-ethics.md) · [中文](book/zh/vol2-ethics.md) |
| **Vol. III** | **Epistemic Responsibility** — System-neutral laws that hold across any consistent ethical standard when agents act under bounded knowledge: risk asymmetry, separating bounded ignorance from willful avoidance of inquiry, and honest information pooling. | [English](book/en/vol3-epistemic-ethics.md) · [中文](book/zh/vol3-epistemic-ethics.md) |

See the full classification matrices and Mermaid dependency graph in **[`book/BLUEPRINT.md`](book/BLUEPRINT.md)**, or read straight through in **[`book/en/FULL_BOOK.md`](book/en/FULL_BOOK.md)**.

---

## Local Build & Verification

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.37.1`) and Python 3.

```bash
# 1. Verify all Lean 4 proofs
lake build

# 2. Audit axioms and regenerate bilingual books + blueprint
python3 scripts/build_book.py

# 3. CI drift check
python3 scripts/build_book.py --check
```

---

## Repository Layout

```text
book/
├── en/                # Readable English book (FULL_BOOK.md + chapters)
├── zh/                # Readable Chinese book (FULL_BOOK.md + chapters)
└── BLUEPRINT.md       # Consistent-system comparison tables & Mermaid DAG
Ethica/
├── Core/              # Possible-world modal semantics & consistency/exclusion primitives
├── Epistemology/      # Multi-agent frameworks & Volume I elimination/branches
├── MetaEthics/        # Volume II neutral axiom switches, exclusions & consistent families
├── Synthesis/         # Volume III system-neutral epistemic responsibility
├── Ethics/            # Standard Deontic Logic (SDL)
└── Audits/            # Historical proof modules referenced by Volumes I & II
scripts/
└── build_book.py      # Lean-to-book compiler & CI verifier
```
