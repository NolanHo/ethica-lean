/-
  Ethica.MetaEthics.Structure
  ============================
  Volume II (Part 1): Neutral Meta-Ethical Framework & Axiom Switches.

  We do NOT presuppose utilitarianism, deontology, or dignity ethics.
  Instead, we:
    2.1 Establish the Fact-Value boundary (Hume's Guillotine), showing normative
        orderings are logically independent of purely descriptive facts.
    2.2 Define neutral structural properties ("axiom switches") that any candidate
        ethical ordering over states may choose to accept or reject.
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Ethics.Deontic
import Ethica.Audits.HumeGuillotine
import Ethica.Audits.ParfitRepugnant

namespace Ethica.MetaEthics

open Ethica.Core
open Ethica.Ethics

/-
@entry
id: 2.1
kind: refutation
volume: II
lean_name: Ethica.MetaEthics.fact_value_separation
depends: [0.1, 0.4]
title_zh: 元伦理边界：为什么事实本身推不出“应当”？
title_en: The Meta-Ethical Boundary: Why Facts Alone Never Entail "Ought"
thesis_zh: 只陈述世界实际上处于什么状态，在逻辑上无法推出任何非平凡的道德规范；任何伦理体系都必须独立引入自己的评价结构。
thesis_en: Purely descriptive statements about what is the case never deductively entail a non-trivial moral obligation; every ethical system requires its own evaluative structure.
prose_zh: |
  在比较任何具体伦理学派之前，元伦理学首先要画清一道边界：描述“世界是什么样”和判断“我们应该怎么做”之间，能不能仅靠逻辑连通？

  休谟在十八世纪指出，许多论证前面几页全在描述经验事实，最后突然跳到了“应当”和“不应该”。我们在语义层面严格检验了这一点：只要一件事本身既可能发生、也可能不发生，那么即使把现实世界的所有客观事实完全固定不变，逻辑上仍然存在两套各自无矛盾的规范框架——一套要求去做这件事，另一套禁止去做同一件事。

  因此，试图从纯事实里“推出”唯一伦理立场的路被排除了。元伦理学真正的工作，是把各种评价标准拆成透明的结构公理，再去检验哪些组合彼此相容、哪些会互相冲突。
prose_en: |
  Before comparing ethical schools, meta-ethics asks a prior question: can purely descriptive facts ever deductively force a moral obligation?

  David Hume observed the unannounced leap from *is* to *ought*. Semantically, keeping every factual truth at a state completely fixed, two equally consistent normative frames can still assign opposite obligations to any contingent action. Deriving ethics from bare facts is therefore ruled out; the real task of meta-ethics is to analyze which evaluative axioms fit together consistently.
formal_zh: 调用休谟铡刀语义独立性定理：对任意偶然命题 `p` 与固定事实前提 `FactualPremises w`，不存在对所有合法道义框架 `F` 普遍成立的从事实到 `Obligatory F p w` 的蕴含。
formal_en: Invokes `hume_guillotine`: for any contingent `p` and descriptive premise `FactualPremises w`, no valid deduction forces `Obligatory F p w` across all `DeonticFrame`s.
@end
-/
theorem fact_value_separation {W : Type u}
    (FactualPremises : WorldProp W) (p : WorldProp W) (w : W)
    (hFacts : FactualPremises w) (hCont : IsContingent p) :
    ¬ (∀ (F : DeonticFrame W), FactualPremises w → Obligatory F p w) :=
  hume_guillotine FactualPremises p w hFacts hCont

/-
@entry
id: 2.2
kind: definition
volume: II
lean_name: Ethica.MetaEthics.IsNormativelyConsistent
depends: [0.1, 2.1]
title_zh: 元伦理公理开关：如何中立地刻画不同的伦理体系？
title_en: Meta-Ethical Axiom Switches: Classifying Ethical Systems Neutrally
thesis_zh: 不预设功利主义、义务论或多元论，而是把所有候选伦理排序共有的结构特征拆成几个独立的公理开关：一致性、完备可比性、可替代性与底线保护。
thesis_en: Rather than endorsing any single school, we represent any candidate ethical system as a strict "better-than" relation and analyze it through independent structural switches: consistency, comparability, substitutability, and threshold protection.
prose_zh: |
  既然事实不能替我们选定唯一的伦理体系，那不同的伦理学派到底分歧在哪里？

  与其在口号上争吵，不如把任何一套伦理体系抽象成同一个中立对象：给定两个可能的结果状态，它回答“前者是否严格优于后者”。在此之上，我们可以像几何学区分公设那样，列出四组最核心的结构开关：
  1. **规范一致性（反对称）**：不能同时宣称甲严格优于乙、又宣称乙严格优于甲；
  2. **完备可比性**：任意两个状态是不是总能比出高低或打平，还是允许某些冲突在理性上“无法比较”；
  3. **无限可替代性**：单个人的损失或生活质量的下降，能不能总靠足够多人的收益来完全抵消；
  4. **底线约束性**：是否存在某些不可拿来参与总量折算的最低门槛。

  接下来我们会看到：并不是所有开关都能同时打开。排除掉自相矛盾的组合后，真正逻辑相容的伦理系统家族就会清晰地浮现出来。
prose_en: |
  If facts do not single out one ethical theory, where do rival theories actually diverge?

  Abstractly, any evaluative framework defines a strict "better-than" relation over outcomes. Much like independent postulates in geometry, we can test any candidate relation against four neutral structural switches:
  1. **Normative consistency (asymmetry)**: never ranking both A strictly above B and B strictly above A;
  2. **Total comparability**: whether every pair of states can be ranked, or whether genuine incomparable dilemmas exist;
  3. **Unbounded substitutability**: whether losses in quality or to one person can always be outweighed by aggregating enough gains elsewhere;
  4. **Threshold protection**: whether a basic floor overrides aggregate compensation.

  Not all switches can be turned on simultaneously—eliminating inconsistent combinations reveals the map of viable ethical systems.
formal_zh: 在任意状态类型 `α` 的严格优于关系 `Better : α → α → Prop` 上定义中立元性质：规范一致性 `IsNormativelyConsistent`（反对称性）、传递性 `IsOrderTransitive` 与完备可比性 `HasTotalComparability`（结合给定等价关系）。
formal_en: Defines neutral structural predicates on any strict moral relation `Better : α → α → Prop`: `IsNormativelyConsistent` (asymmetry), `IsOrderTransitive`, and `HasTotalComparability`.
@end
-/

/-- Switch 1: Normative Consistency (Asymmetry) — never ranks both `x > y` and `y > x`. -/
def IsNormativelyConsistent {α : Type u} (Better : α → α → Prop) : Prop :=
  ∀ x y, Better x y → ¬ Better y x

/-- Switch 2: Order Transitivity — if `x > y` and `y > z`, then `x > z`. -/
def IsOrderTransitive {α : Type u} (Better : α → α → Prop) : Prop :=
  ∀ x y z, Better x y → Better y z → Better x z

/-- Switch 3: Total Comparability (relative to an equivalence `Equiv`). -/
def HasTotalComparability {α : Type u} (Better Equiv : α → α → Prop) : Prop :=
  ∀ x y, Better x y ∨ Better y x ∨ Equiv x y

/-- Switch 4 (Population Ethics): Unbounded Quantity-over-Quality Substitutability. -/
def AllowsUnboundedSubstitution (Better : PosPopulation → PosPopulation → Prop) : Prop :=
  ∀ (A : PosPopulation) (ε : Nat), 0 < ε →
    ∃ Z : PosPopulation, (∀ u ∈ Z, u = ε) ∧ Better Z A

/-- Switch 5 (Population Ethics): Threshold Protection (rejecting dignity/quality trade-offs). -/
def AllAtLeast (pop : PosPopulation) (threshold : Nat) : Prop :=
  pop ≠ [] ∧ ∀ u ∈ pop, threshold ≤ u

def AllBelow (pop : PosPopulation) (threshold : Nat) : Prop :=
  ∀ u ∈ pop, u < threshold

def HasMemberBelow (pop : PosPopulation) (threshold : Nat) : Prop :=
  ∃ u ∈ pop, u < threshold

def ProtectsFlourishing (Better : PosPopulation → PosPopulation → Prop) (flourish : Nat) : Prop :=
  ∀ A Z, AllAtLeast A flourish → AllBelow Z flourish → ¬ Better Z A

def ProtectsDignityFloor (Better : PosPopulation → PosPopulation → Prop) (floor : Nat) : Prop :=
  ∀ Fair Exploit, AllAtLeast Fair floor → HasMemberBelow Exploit floor → Better Fair Exploit

end Ethica.MetaEthics
