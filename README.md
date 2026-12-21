<div align="center">

# ethica-lean

**Philosophy as Skeleton, Specific Disciplines as Flesh (Lean 4)**  
*Meta-Epistemology & Meta-Ethics branching into Decision Science, Statistics, Game Theory, and Social Choice*

**English** | [简体中文](README.zh-CN.md) | **[Table of Contents (EN)](book/en/README.md)** | **[中文目录](book/zh/README.md)** | [System Blueprint](book/BLUEPRINT.md)

</div>

---

## Architecture: Philosophy as Skeleton, Disciplines as Flesh

Instead of endorsing a single philosophical doctrine upfront, **ethica-lean** builds minimal, neutral meta-structures in **Lean 4**, relaxes ideal assumptions step by step, and grows directly into landmark theorems across probability, decision theory, game theory, and welfare economics.

Each chapter is compiled from Lean 4 into its own focused Markdown file with previous/next navigation, pairing readable prose with collapsible Lean 4 proofs.

---

## Chapters

| Volume | Chapter & Scope | Read |
| :--- | :--- | :--- |
| **Vol. 0** | **Basic Concepts & Notation** — World states, propositions (`p v`), closeness, reflexivity, transitivity, and modal operators. | [English](book/en/vol0/01-foundations.md) · [中文](book/zh/vol0/01-foundations.md) |
| **Vol. I** | **Ch. 1 · Epistemology Foundations** — JTB → Modal Logic → `S5 ⊂ Safety ⊂ Credence`, Common Knowledge, Cromwell's Rule, Order Invariance, Confirmation & Shannon Surprisal. | [English](book/en/vol1/01-epistemology.md) · [中文](book/zh/vol1/01-epistemology.md) |
| **Vol. I** | **Ch. 2 · Decision Science & Statistics** — Dutch Book Theorem (Ramsey / de Finetti), Soft Bayes & Base Rate Fallacy, Good's Value of Information. | [English](book/en/vol1/02-decision-science.md) · [中文](book/zh/vol1/02-decision-science.md) |
| **Vol. I** | **Ch. 3 · Game Theory & Social Epistemology** — Aumann's Agreement Theorem, BHW Information Cascades. | [English](book/en/vol1/03-game-theory.md) · [中文](book/zh/vol1/03-game-theory.md) |
| **Vol. II** | **Ch. 1 · Meta-Ethical Foundations** — Fact–value boundary, four structural axes, and three consistent families (Consequentialism, Constraint Ethics, Value Pluralism) with their logical costs. | [English](book/en/vol2/01-meta-ethics.md) · [中文](book/zh/vol2/01-meta-ethics.md) |
| **Vol. II** | **Ch. 2 · Social Choice & Welfare Economics** — Condorcet's Voting Paradox and Amartya Sen's Impossibility of a Paretian Liberal. | [English](book/en/vol2/02-social-choice.md) · [中文](book/zh/vol2/02-social-choice.md) |
| **Vol. III** | **When Bounded Knowledge Meets Ethical Choice** — System-neutral laws across any consistent normative standard: risk asymmetry, separating unavoidable ignorance from willful avoidance, and honest information pooling. | [English](book/en/vol3/01-epistemic-responsibility.md) · [中文](book/zh/vol3/01-epistemic-responsibility.md) |

Start reading sequentially from **[Volume 0](book/en/vol0/01-foundations.md)**, browse the **[Table of Contents](book/en/README.md)**, or inspect the **[Cross-Discipline Blueprint](book/BLUEPRINT.md)**.

---

## Local Build & Verification

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.37.1`) and Python 3.

```bash
# 1. Verify all Lean 4 proofs
lake build

# 2. Audit axioms and regenerate chapter files + blueprint
python3 scripts/build_book.py

# 3. CI drift check
python3 scripts/build_book.py --check
```

---

## Repository Layout

```text
book/
├── en/                # Chapter-by-chapter English edition (vol0/..vol3/)
├── zh/                # Chapter-by-chapter Chinese edition (vol0/..vol3/)
└── BLUEPRINT.md       # Cross-discipline maps & Mermaid dependency graph
Ethica/
├── Core/              # Possible-world modal semantics & consistency/exclusion primitives
├── Epistemology/      # Ch.1 Dialectics, Ch.2 DecisionTheory, Ch.3 SocialEpistemology
├── MetaEthics/        # Ch.1 Structure/Exclusions/Systems, Ch.2 SocialChoice
├── Synthesis/         # Volume III system-neutral epistemic responsibility
├── Ethics/            # Standard Deontic Logic (SDL)
└── Audits/            # Historical proof modules referenced across Volumes I & II
scripts/
└── build_book.py      # Multi-file chapter compiler & CI verifier
```
