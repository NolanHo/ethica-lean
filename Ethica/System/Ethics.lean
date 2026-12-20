/-
  Ethica.System.Ethics
  =====================
  Volume II of the Constructive System: Axiomatic Dignity & Preference Ethics.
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
title_zh: 两条坦诚的价值起点：尊严底线与充实生活
title_en: Two Open Starting Values: Dignity and Flourishing
thesis_zh: 道德判断不能从冰冷的事实里凭空变出来；我们干脆把最根本的两条底线摆在开头——每个人都有不可侵犯的基本尊严，而且“真正值得过的生活”高于“仅仅勉强活着”。
thesis_en: Morality cannot be smuggled out of raw facts, so we state our two starting values openly: every person has a floor of basic dignity, and genuinely flourishing life stands strictly above bare survival.
prose_zh: |
  早在十八世纪，哲学家休谟就指出过一个陷阱（见附录 A4）：你列举再多“世界事实上是什么样”，也推不出“我们应该怎么做”。凡是声称自己“没有任何价值预设”的道德理论，往往只是把预设藏了起来。

  与其遮遮掩掩，我们在这里直接给出整个伦理体系的两条基石标尺：
  1. **尊严底线**：每一个个体都应保有最低限度的安全、自主与体面，任何社会安排都不应把任何人推到这条线以下；
  2. **充实门槛**：高于基本尊严之上，还存在着真正丰盈、有意义、值得去过的生活水准，它与“刚刚好不算受苦的勉强存活”有着本质差别。
prose_en: |
  David Hume warned centuries ago (Appendix A4) that no list of bare facts can ever deduce what we *ought* to do. Any ethical theory claiming to have no value assumptions is merely hiding them.

  We instead place two transparent benchmarks at the foundation of our ethics:
  1. **A Dignity Floor**, below which no individual should ever be pushed;
  2. **A Flourishing Threshold**, strictly higher than bare dignity, distinguishing richly worthwhile lives from lives that are barely worth living.
formal_zh: 定义规范参数结构 `DignityStandards`，显式包含尊严底线 `dignityFloor`、繁荣门槛 `flourishingFloor` 及严格序关系 `dignityFloor < flourishingFloor`。
formal_en: Structure `DignityStandards` explicitly stipulates `dignityFloor`, `flourishingFloor`, and the strict ordering `dignityFloor < flourishingFloor`.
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
title_zh: 比较两个世界好坏的三步顺序
title_en: Three Steps for Judging Which World Is Better
thesis_zh: 判断一种社会方案是否比另一种更好，先看有没有人失去尊严，再看大家是否过得充实，前两条都打平时，才去比较幸福总量。
thesis_en: To compare two societies, check first whether everyone's dignity is protected, second whether people genuinely flourish, and only then compare total well-being.
prose_zh: |
  如果我们只看“所有人幸福加起来的总分”，就会闹出很可怕的荒唐事（比如牺牲一个人来换大家的开心，或者把高质量的生活稀释成几十亿份勉强糊口的人生）。

  但完全不管总福利也不合理。解决的办法其实像查字典一样自然——**按先后顺序排优先级**：
  - **第一顺位（守住底线）**：一个没人落到尊严底线以下的社会，永远胜过一个靠牺牲少数人建起来的社会；
  - **第二顺位（守住质量）**：在人人有尊严的前提下，一个大家过得真正充实繁荣的社会，永远胜过一个所有人都在勉强维持生计的社会；
  - **第三顺位（增进总福利）**：只有前两道关都过关且不相上下时，才把大家的幸福加总，谁的总分高谁更好。
prose_en: |
  Judging societies solely by adding up total happiness leads to disturbing conclusions—trading away an innocent person's rights, or diluting wonderful lives into billions of barely tolerable ones.

  Yet total well-being still matters once basic boundaries are respected. We therefore order our judgments like entries in a dictionary:
  1. **Dignity first**: protecting every individual's basic floor overrides any trade-off that violates someone's dignity;
  2. **Quality second**: a genuinely flourishing society outweighs a society where everyone merely scrapes by;
  3. **Aggregate welfare third**: once both guardrails are satisfied, more total well-being is better.
formal_zh: 在 `DignityStandards` 上定义三层词典式道德排序 `DignityBetter S P Q`：先比全员尊严底线，次比繁荣门槛，最后在反稀释约束下比较总福利 `BetterTotal P Q`。
formal_en: Three-tier lexicographic ordering `DignityBetter S P Q` over populations: Tier 1 enforces universal `dignityFloor`, Tier 2 enforces `flourishingFloor`, and Tier 3 breaks ties by `BetterTotal P Q`.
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
title_zh: 再庞大的人海，也不能用“勉强活着”替代“好好活着”
title_en: Sheer Numbers Cannot Replace Flourishing Lives
thesis_zh: 无论把人口扩张到多少亿，一个所有人都在勉强维持生计的世界，永远不会在道德上比一个大家真正幸福充实的世界更好。
thesis_en: No matter how massive a population grows, a world of people barely getting by can never morally outweigh a world where people genuinely flourish.
prose_zh: |
  哲学家帕菲特曾经提出过一个让功利主义者非常难堪的难题（见附录 A6）：如果你只看“幸福总分”，那么只要人足够多，哪怕每个人每天只比绝望多出微弱的一点点盼头，一千亿个这样的人加起来的“总分”，也会压过一百万个极度幸福、自由充实的人。

  这显然违背了我们对美好生活最起码的直觉。而在我们刚才确立的三步顺序里，计算机已经严格证明：**数量再大，也跨不过质量的门槛**。那个令人不安的“厌恶结论”，在这里被彻底挡在了门外。
prose_en: |
  Derek Parfit famously showed (Appendix A6) that pure Total Utilitarianism forces an eerie verdict: a vast world of billions whose lives are barely worth living must rank above a thriving society of deeply happy people, simply because tiny positives add up.

  Under our three-step ordering, Lean certifies that no population size can ever cross the flourishing barrier—Parfit's Repugnant Conclusion is strictly impossible here.
formal_zh: 对任意满足全员繁荣的群体 `A` 与任意全员低于繁荣门槛的群体 `Z`，恒有 `¬ DignityBetter S Z A`。
formal_en: For any `A` with `AllAtLeast A S.flourishingFloor` and any `Z` with `AllBelow Z S.flourishingFloor`, `¬ DignityBetter S Z A`.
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
title_zh: 任何人的基本尊严，都不能拿来换多数人的快乐
title_en: No One's Basic Dignity May Be Traded for the Majority's Pleasure
thesis_zh: 只要一个方案保住了每个人的基本尊严，它就永远胜过任何把哪怕一个人踩在底线以下的方案——哪怕后者让其余一万人欢欣鼓舞。
thesis_en: A fair arrangement that preserves everyone's dignity always beats an arrangement that pushes even a single person below the dignity floor, no matter how thrilled everyone else is.
prose_zh: |
  科幻小说《离开奥梅拉斯的人》里有一个著名场景：一座无比富足快乐的完美城市，前提是地下室里必须关着一个终生受苦的孩子。

  如果道德只是一笔算术账，一万个人的幸福加起来轻而易举就能碾压一个孩子的痛苦，替罪羊就会显得“划算”。但本定理在体系最底层画下了一道不可逾越的红线：**人的尊严不是可以拿来凑总分的筹码**。哪怕只伤害一个无辜者的基本尊严，再庞大的集体红利也不能让这件事变得正当。
prose_en: |
  Ursula K. Le Guin's story *The Ones Who Walk Away from Omelas* imagines a blissful city whose prosperity depends on the misery of a single locked-away child.

  Pure arithmetic says one child's suffering is easily outweighed by ten thousand happy citizens. This theorem makes individual dignity non-tradable: no collective surplus can justify pushing even one person below the basic floor.
formal_zh: 凡全员满足 `dignityFloor` 的群体 `Fair`，对任意存在成员低于 `dignityFloor` 的群体 `Exploit`，恒有 `DignityBetter S Fair Exploit`。
formal_en: Whenever `AllAtLeast Fair S.dignityFloor` and `HasMemberBelow Exploit S.dignityFloor`, `DignityBetter S Fair Exploit` holds regardless of total welfare.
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
title_zh: 即使犯了错，依然存在“当下能做的最好补救”
title_en: Even After a Mistake, There Is Always a Best Way to Repair It
thesis_zh: 道德不是一套“一旦违约就彻底作废”的玻璃规矩；只要现实中还有几条可选的出路，就一定存在当下最值得去做的补救方案。
thesis_en: Ethics does not shatter the moment someone makes a mistake; whenever finite options remain open, there is always a best remedial course of action.
prose_zh: |
  早期的规范逻辑曾闹过一个大笑话（见附录 A5 的齐硕姆悖论）：你本来答应去帮邻居，但最后爽约没去；按常识，既然决定不去，你至少不该打电话骗邻居说“我马上到”。可传统逻辑一旦看到你违背了第一个承诺，整套推理就直接瘫痪、推出自相矛盾。

  现实中的人总会犯错。一套好用的伦理体系，必须能在“已经搞砸了”之后继续给人指路。在这里，只要我们按好坏顺序为各种处境排个名，那么无论你眼下已经偏离理想多远，只要手里还有有限个可选方案，就一定能挑出**当下最好的补救做法**，绝不会陷入逻辑死机。
prose_en: |
  Classical deontic logic suffered from an absurd flaw (Appendix A5): once you broke a primary promise, the entire logical system collapsed into contradiction and couldn't even tell you how to minimize the damage afterward.

  Real people make mistakes, and real ethics must still guide what we do *next*. By ranking reachable outcomes by preference, we prove that as long as finitely many options remain after a failure, a best remedial action always exists.
formal_zh: 对任意偏好模型 `M : PreferenceModel W` 及任意有限非空候选世界列表 `options`，必存在 `best ∈ options` 使得对所有 `u ∈ options` 均有 `M.rank u ≤ M.rank best`。
formal_en: For any `PreferenceModel W` and any finite non-empty list `options`, there exists `best ∈ options` maximizing `M.rank`.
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
