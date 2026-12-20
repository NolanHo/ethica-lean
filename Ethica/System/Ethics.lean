/-
  Ethica.System.Ethics
  ===============================
  Volume II of the Constructive System: Axiomatic Dignity & Preference Ethics.

  Responding to Hume's Guillotine (A4), Chisholm's Paradox (A5), and Parfit's
  Repugnant Conclusion (A6), this volume explicitly declares its normative axioms
  (never disguising values as mere facts):
    - Value Axiom 1 (Dignity Threshold): Lives above a dignity floor must not be
      sacrificed merely to increase aggregate utility.
    - Value Axiom 2 (Anti-Dilution / Flourishing Guard): Arbitrarily large numbers
      of "barely worth living" lives cannot outweigh a flourishing population.
    - Value Axiom 3 (Preference-Based Remedial Duty): Obligations are evaluated via
      dyadic preference orders so that sub-ideal repair duties always remain coherent.
-/

import Ethica.Core.Modal
import Ethica.Audits.ChisholmParadox
import Ethica.Audits.ParfitRepugnant

namespace Ethica.System

open Ethica.Core
open Ethica.Ethics

/-
@entry
id: A2.1
kind: axiom
volume: II
lean_name: Ethica.System.DignityStandards
depends: []
title_zh: 显式价值公理：尊严底线与繁荣门槛
title_en: Explicit Value Axiom: Dignity Floor & Flourishing Threshold
statement_zh: 遵循休谟铡刀的界限，本伦理体系不试图从纯事实陈述推演规范，而是显式声明两项价值公理基准：（1）尊严底线 `dignityFloor`（任何个体均不应被压低至此界限之下）；（2）繁荣门槛 `flourishingFloor > dignityFloor`（区分“值得过的繁荣生活”与“仅勉强维持存续的生活”）。
statement_en: Respecting Hume's Guillotine, this system explicitly declares two normative benchmarks: a universal `dignityFloor` below which no person may be pushed, and a `flourishingFloor > dignityFloor` separating genuinely flourishing lives from barely-worth-living existence.
commentary_zh: |
  休谟铡刀（见附录 A4）确立了一项基本的方法论诚实原则：任何规范伦理学都必须承担显式的价值前提，而不能将其隐匿于经验事实的修辞之中。
  据此，本卷在开篇即以公理形式确立两项规范基准，赋予个体尊严底线与生命繁荣质量以词典式优先权。
commentary_en: |
  Hume's Guillotine (Appendix A4) proves that no honest ethical system can derive "ought" from "is" alone.
  We therefore place our normative axioms in plain sight: individual dignity and genuine flourishing hold
  lexicographic priority over mere headcount aggregation.
@end
-/

/-- Explicit normative benchmark parameters declared by our ethical system. -/
structure DignityStandards where
  dignityFloor     : Nat
  flourishingFloor : Nat
  floor_lt_flourish : dignityFloor < flourishingFloor

/-- Every member of a non-empty population satisfies a given welfare floor. -/
def AllAtLeast (pop : PosPopulation) (threshold : Nat) : Prop :=
  pop ≠ [] ∧ ∀ u ∈ pop, threshold ≤ u

/-- Every member of a population lies strictly below a threshold. -/
def AllBelow (pop : PosPopulation) (threshold : Nat) : Prop :=
  ∀ u ∈ pop, u < threshold

/-- At least one member of the population falls strictly below a threshold. -/
def HasMemberBelow (pop : PosPopulation) (threshold : Nat) : Prop :=
  ∃ u ∈ pop, u < threshold

/-
@entry
id: D2.1
kind: definition
volume: II
lean_name: Ethica.System.DignityBetter
depends: [A2.1]
title_zh: 尊严词典序道德排序
title_en: Lexicographic Dignity-Bounded Moral Ordering
statement_zh: 社会状态 `P` 严格优于 `Q`（`DignityBetter S P Q`），当且仅当满足以下词典式优先级之一：（1）`P` 保住了全员尊严底线，而 `Q` 中存在跌破尊严底线的受害者；（2）双方都守住尊严底线，但 `P` 实现全员繁荣而 `Q` 全员未达繁荣门槛；（3）在前两层等价时，再比较总福利高低。
statement_en: State `P` is morally better than `Q` under `DignityBetter S` lexicographically: first by protecting universal dignity, second by prioritizing genuinely flourishing societies over uniformly sub-flourishing ones, and third by aggregate welfare.
commentary_zh: |
  这一三层词典式道德排序并未全盘否定福利聚合，而是为其划定了严格的规范边界：
  只有在全员尊严得以保全、且不以生命质量的大幅折损换取人口规模扩张的前提下，总福利比较方才生效。
commentary_en: |
  This three-tier lexicographic ordering keeps welfare optimization inside two strict moral guardrails:
  aggregate utility only acts as a tie-breaker after universal dignity and flourishing quality are respected.
@end
-/
def DignityBetter (S : DignityStandards) (P Q : PosPopulation) : Prop :=
  -- Tier 1: Universal dignity beats any society with dignity violations
  (AllAtLeast P S.dignityFloor ∧ HasMemberBelow Q S.dignityFloor) ∨
  -- Tier 2: Among dignity-respecting societies, universal flourishing beats uniformly sub-flourishing
  (AllAtLeast P S.dignityFloor ∧ AllAtLeast Q S.dignityFloor ∧
   AllAtLeast P S.flourishingFloor ∧ AllBelow Q S.flourishingFloor) ∨
  -- Tier 3: When neither Tier 1 nor Tier 2 distinguishes them, compare total welfare
  (AllAtLeast P S.dignityFloor ∧ AllAtLeast Q S.dignityFloor ∧
   ¬ (AllAtLeast Q S.flourishingFloor ∧ AllBelow P S.flourishingFloor) ∧
   BetterTotal P Q)

/-
@entry
id: M2.1
kind: theorem
volume: II
lean_name: Ethica.System.dignity_ethics_blocks_repugnant_conclusion
depends: [A2.1, D2.1]
title_zh: 帕菲特“厌恶结论”阻断定理
title_en: Blocking Parfit's Repugnant Conclusion
statement_zh: 对任意全员达到繁荣门槛的群体 `A`，以及任意规模但全员仅处于“勉强值得活”（低于繁荣门槛）的群体 `Z`，无论 `Z` 的人口扩张到多大、总福利多高，`Z` 永远不会在道德上优于 `A`（`¬ DignityBetter S Z A`）。
statement_en: For any flourishing population `A` and any population `Z` of lives below the flourishing threshold—no matter how enormous `Z` grows—`Z` is NEVER morally better than `A`.
commentary_zh: |
  附录 A6 已证明无约束的总功利主义必然滑向帕菲特的“厌恶结论”。
  在尊严词典序伦理下，Lean 严格证明：单纯的人口数量累加无法逾越繁荣质量的词典式界限，
  从而彻底阻断了以海量低质存续替代繁荣社会的推论路径。
commentary_en: |
  Appendix A6 proved that unconstrained Total Utilitarianism inevitably collapses into Parfit's
  Repugnant Conclusion. Here Lean certifies that our dignity-and-flourishing guardrails strictly
  block that collapse regardless of population size.
@end
-/
theorem dignity_ethics_blocks_repugnant_conclusion
    (S : DignityStandards) (A Z : PosPopulation)
    (hA_flourish : AllAtLeast A S.flourishingFloor)
    (hZ_barely : AllBelow Z S.flourishingFloor) :
    ¬ DignityBetter S Z A := by
  have hA_dignity : ∀ u ∈ A, S.dignityFloor ≤ u := by
    intro u hu
    have h1 := hA_flourish.2 u hu
    have h2 := S.floor_lt_flourish
    omega
  intro hBetter
  rcases hBetter with ⟨_, ⟨u, huA, hlt⟩⟩ | ⟨_, _, hZ_fl, _⟩ | ⟨_, _, hGuard, _⟩
  · -- Tier 1 impossible: A has no member below dignityFloor
    have hge := hA_dignity u huA
    omega
  · -- Tier 2 impossible: Z cannot be all >= flourishingFloor while all < flourishingFloor
    obtain ⟨u, huZ⟩ : ∃ u, u ∈ Z := by
      cases Z with
      | nil => exact False.elim (hZ_fl.1 rfl)
      | cons x xs => exact ⟨x, List.mem_cons_self⟩
    have hge := hZ_fl.2 u huZ
    have hlt := hZ_barely u huZ
    omega
  · -- Tier 3 explicitly blocked by anti-dilution guard
    exact hGuard ⟨hA_flourish, hZ_barely⟩

/-
@entry
id: M2.2
kind: theorem
volume: II
lean_name: Ethica.System.dignity_floor_protects_minority
depends: [A2.1, D2.1]
title_zh: 少数人尊严不可牺牲定理
title_en: Protection of Minority Dignity Against Utilitarian Sacrifice
statement_zh: 任何守住全员尊严底线的社会 `Fair`，严格优于任何把至少一位成员压到尊严底线以下的社会 `Exploit`——即使 `Exploit` 中其他成员获得了天文数字般的总福利。
statement_en: Any society `Fair` preserving universal dignity is strictly morally better than any society `Exploit` that pushes even a single person below the dignity floor, regardless of aggregate utility.
commentary_zh: |
  经典功利主义长期面临“牺牲无辜少数以增进多数总福利”的规范困境。
  本定理在公理结构上确立了个体尊严的不可让渡性：任何以侵蚀个体尊严底线为代价换取的总量增益，均严格劣于保全普遍尊严的状态。
commentary_en: |
  Classical utilitarianism permits sacrificing one innocent person whenever the aggregate gain to
  others is large enough. This theorem proves that our Tier-1 guardrail turns individual dignity
  into a non-tradable constraint.
@end
-/
theorem dignity_floor_protects_minority
    (S : DignityStandards) (Fair Exploit : PosPopulation)
    (hFair : AllAtLeast Fair S.dignityFloor)
    (hExploit : HasMemberBelow Exploit S.dignityFloor) :
    DignityBetter S Fair Exploit :=
  Or.inl ⟨hFair, hExploit⟩

/-
@entry
id: M2.3
kind: theorem
volume: II
lean_name: Ethica.System.subideal_repair_always_exists
depends: [A2.1]
title_zh: 有限世界次优补救义务存在定理
title_en: Existence of Coherent Remedial Obligations After Violation
statement_zh: 在任何有限非空的可行替代世界列表中，即使行动者已经违背了首要义务（处于次优条件 `cond` 下），必然存在一个道德评分最高的“最优补救世界”，使得二元补救义务在人类犯错后依然清晰可定义，永不崩塌。
statement_en: Over any finite non-empty list of reachable sub-ideal worlds after a moral failure, there always exists a maximally ranked world, guaranteeing that remedial obligations remain coherent rather than collapsing into contradiction.
commentary_zh: |
  附录 A5（齐硕姆悖论）揭示了标准道义逻辑（SDL）的结构缺陷：一旦行动者违背首要义务，系统即导出矛盾 `False`，丧失对后续补救行为的规范指导能力。
  本定理证明，在偏好排序驱动的二元义务语义下，只要违约后仍存在有限非空的可行替代状态，最优补救义务便恒常存在且保持一致。
commentary_en: |
  Chisholm's Paradox (Appendix A5) shows that Standard Deontic Logic explodes into contradiction once
  a primary duty is violated. Using preference-ranked worlds, we prove that as long as finitely many
  viable options remain, a best remedial course of action always exists.
@end
-/
theorem subideal_repair_always_exists {W : Type u} (M : PreferenceModel W)
    (options : List W) (hne : options ≠ []) :
    ∃ best ∈ options, ∀ u ∈ options, M.rank u ≤ M.rank best := by
  induction options with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      exact Nat.le_refl _
    | cons y ys =>
      obtain ⟨best, hMem, hMax⟩ := ih (List.cons_ne_nil y ys)
      by_cases h : M.rank x ≤ M.rank best
      · refine ⟨best, List.mem_cons_of_mem x hMem, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact h
        · exact hMax u hu'
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Nat.le_refl _
        · have h1 := hMax u hu'
          omega

end Ethica.System
