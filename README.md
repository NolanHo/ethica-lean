<div align="center">

# ethica-lean

**Philosophy as Skeleton, Specific Disciplines as Flesh (Lean 4)**  
*Meta-Epistemology & Meta-Ethics branching into Decision Science, Statistics, Game Theory, and Social Choice*

**English** | [简体中文](README.zh-CN.md) | **[Read the Book (EN)](book/en/FULL_BOOK.md)** | **[阅读中文全书](book/zh/FULL_BOOK.md)** | [System Blueprint](book/BLUEPRINT.md)

</div>

---

## Architecture: Philosophy as Skeleton, Disciplines as Flesh

Instead of endorsing a single philosophical doctrine upfront, **ethica-lean** builds minimal, neutral meta-structures in **Lean 4**, relaxes ideal assumptions step by step, and grows directly into landmark theorems across probability, decision theory, game theory, and welfare economics.

Every section is compiled from Lean 4 into two layers: readable prose (with clear mathematics once probability enters) and a collapsible verification block showing the formal statement, axiom dependencies, and Lean 4 proof.

---

## Structure

| Volume | Chapters & Disciplines | Read |
| :--- | :--- | :--- |
| **Vol. 0** | **Basic Concepts & Notation** — World states, propositions (`p v`), closeness, reflexivity, transitivity, and modal operators. | [English](book/en/vol0-foundations.md) · [中文](book/zh/vol0-foundations.md) |
| **Vol. I** | **How Do We Come to Know?**<br>• **Ch. 1 (Epistemology)**: JTB → Modal Logic → `S5 ⊂ Safety ⊂ Credence`, Common Knowledge, Cromwell's Rule, Order Invariance, Confirmation & Shannon Surprisal.<br>• **Ch. 2 (Decision Science & Statistics)**: Dutch Book Theorem (Ramsey / de Finetti), Soft Bayes & Base Rate Fallacy, Good's Value of Information.<br>• **Ch. 3 (Game Theory & Social Epistemology)**: Aumann's Agreement Theorem, BHW Information Cascades. | [English](book/en/vol1-epistemology.md) · [中文](book/zh/vol1-epistemology.md) |
| **Vol. II** | **The Structure of Ethical Systems**<br>• **Ch. 1 (Meta-Ethics)**: Fact–value boundary, four structural axes, and three consistent families (Consequentialism, Constraint Ethics, Value Pluralism) with their logical costs.<br>• **Ch. 2 (Social Choice & Welfare Economics)**: Condorcet's Voting Paradox and Amartya Sen's Impossibility of a Paretian Liberal. | [English](book/en/vol2-ethics.md) · [中文](book/zh/vol2-ethics.md) |
| **Vol. III** | **When Bounded Knowledge Meets Ethical Choice** — System-neutral laws across any consistent normative standard: risk asymmetry under uncertainty, separating unavoidable ignorance from willful avoidance of inquiry, and honest information pooling. | [English](book/en/vol3-epistemic-ethics.md) · [中文](book/zh/vol3-epistemic-ethics.md) |

See the complete comparison tables and Mermaid dependency graph in **[`book/BLUEPRINT.md`](book/BLUEPRINT.md)**, or read straight through in **[`book/en/FULL_BOOK.md`](book/en/FULL_BOOK.md)**.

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
└── BLUEPRINT.md       # Cross-discipline maps & Mermaid dependency graph
Ethica/
├── Core/              # Possible-world modal semantics & consistency/exclusion primitives
├── Epistemology/      # Ch.1 Dialectics, Ch.2 DecisionTheory, Ch.3 SocialEpistemology
├── MetaEthics/        # Ch.1 Structure/Exclusions/Systems, Ch.2 SocialChoice
├── Synthesis/         # Volume III system-neutral epistemic responsibility
├── Ethics/            # Standard Deontic Logic (SDL)
└── Audits/            # Historical proof modules referenced across Volumes I & II
scripts/
└── build_book.py      # 3-level (Volume/Chapter/Section) book compiler & CI verifier
```
