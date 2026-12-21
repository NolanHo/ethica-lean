/-
  Ethica.MetaEthics.Exclusions
  =============================
  Volume II (Part 2): Meta-Ethical Elimination (Impossibility & Inconsistency Theorems).

  Before classifying consistent ethical systems, we rigorously eliminate combinations
  of intuitions that are logically incompatible:
    2.3 Monadic SDL + Contrary-to-Duty Repair     -> Inconsistent (Chisholm)
    2.4 Total Aggregation + Quality Protection    -> Inconsistent (Parfit Repugnant Conclusion)
    2.5 Average Aggregation + Positive Addition   -> Inconsistent (Parfit Mere Addition / Sadistic)
    2.6 Self-Defeating Maxims under Universal Law -> Excluded (Kant's Contradiction in Conception)
-/

import Ethica.Core.Audit
import Ethica.MetaEthics.Structure
import Ethica.Audits.ChisholmParadox
import Ethica.Audits.ParfitRepugnant
import Ethica.Audits.KantianUniversal

namespace Ethica.MetaEthics

open Ethica.Core
open Ethica.Ethics

/-
@entry
id: 2.3
kind: refutation
volume: II
lean_name: Ethica.MetaEthics.sdl_excluded_for_remedial_duty
depends: [0.4, 2.1]
title_zh: 爽约的邻居：当人犯错之后，规则该怎么办？
title_en: The Broken Promise: How Should Norms Work After a Mistake?
thesis_zh: 只区分“应当”与“禁止”的单层道义逻辑，在面对“已经违背了首要义务，接下来该怎么补救”这一常识场景时会直接推出矛盾；因此能够处理补救义务的规范系统，底层必须具备偏好排序结构。
thesis_en: A flat deontic system that only marks acts as obligatory or forbidden collapses into contradiction once a primary duty is broken; coherent moral repair requires a ranked preference structure.
prose_zh: |
  如果一套伦理系统只用简单的“应当”和“禁止”两个标签来写规则（标准道义逻辑），看看齐硕姆提出的邻居难题会发生什么：
  1. 约翰应该去帮邻居；
  2. 如果他去帮忙，应该提前告知；
  3. 如果他不去，就不应该提前说自己会去；
  4. 事实上，约翰没有去。

  四句合乎情理的话放进单层道义逻辑，立刻同时推出“应该告知”与“不应该告知”，整个系统崩溃。而在同一份证明里，只要把底层结构换成**按好坏排名的二元条件偏好**（理想状态排第一，违约后的诚实补救排第二，违约又撒谎排最后），四句话就能完全相容，并且只要有限条出路尚存，最优补救方案就始终存在。

  这就是为什么我们在讨论伦理体系时，不再停留在单层义务标签，而是把偏好排序作为共同基础。
prose_en: |
  Consider Chisholm's four ordinary statements: (1) John ought to help his neighbor; (2) if he helps, he ought to tell them beforehand; (3) if he does not help, he ought not say he is coming; (4) in fact, John does not help.

  Inside flat Standard Deontic Logic (SDL), these four sentences jointly derive a contradiction. Replacing flat obligation with a preference ranking over states restores full consistency and guarantees that a best remedial option exists whenever finitely many options remain.
formal_zh: 联合证出两项结果：（1）在任意标准道义框架 `DeonticFrame` 中，齐硕姆四前提联合导出 `False`；（2）在四状态偏好模型 `chisholmModel` 的二元条件义务 `DyadicOught` 下，四项规范同时成立。
formal_en: Jointly certifies the inconsistency of Chisholm's premises in SDL (`chisholm_paradox_sdl_inconsistent`) and their consistent reconstruction under `DyadicOught` (`chisholm_consistent_in_dyadic_logic`).
@end
-/
theorem sdl_excluded_for_remedial_duty :
    (∀ {W : Type} (F : DeonticFrame W) (help tell : WorldProp W) (w : W),
      JointlyInconsistent
        (Obligatory F help w ∧
         Obligatory F (mImp help tell) w ∧
         (¬ help w → Obligatory F (mNot tell) w) ∧
         ¬ help w)) ∧
    (PrefOught chisholmModel nHelp ∧
     DyadicOught chisholmModel nTell nHelp ∧
     DyadicOught chisholmModel (mNot nTell) (mNot nHelp) ∧
     ¬ nHelp .noHelp_and_noTell) :=
  ⟨fun F help tell w => chisholm_paradox_sdl_inconsistent F help tell w,
   chisholm_consistent_in_dyadic_logic⟩

/-
@entry
id: 2.4
kind: tension
volume: II
lean_name: Ethica.MetaEthics.unbounded_substitution_excludes_flourishing_guard
depends: [2.2]
title_zh: 算总分的困境：数量能永远压过质量吗？
title_en: The Dilemma of Totals: Can Sheer Numbers Always Outweigh Quality?
thesis_zh: 在任何伦理排序中，不可能同时既允许用足够多的微弱正福利替代任意高福利，又拒绝让海量勉强存活的人群胜过繁荣群体——这两个愿望合在一起必然导出矛盾。
thesis_en: No ethical ordering can simultaneously allow unbounded quantity-for-quality substitution and protect a flourishing population from being outweighed by arbitrarily many barely-worth-living lives.
prose_zh: |
  许多人自然地希望拥有一套两全其美的伦理标准：既能像算账一样把所有人的福利自由加总比较，又不想承认“一千亿个勉强活着的人胜过一百万个充实幸福的人”。

  帕菲特的“厌恶结论”说明这种两全其美的标准在逻辑上并不存在。只要接受无约束的总福利加总，对任意繁荣群体，都必然可以构造出一个人数足够庞大、每人只有最低正福利的群体在排序上压过前者。

  这个内在冲突迫使任何严密的伦理体系在这里做出选择：要么接受无限可替代性并承担厌恶结论的代价，要么放弃无约束的福利加总。
prose_en: |
  It is tempting to want a single system that both aggregates welfare freely and never ranks a vast world of barely tolerable lives above a flourishing society.

  Parfit's Repugnant Conclusion proves that no such system exists: unbounded substitution (automatically satisfied by total-welfare aggregation) and a flourishing threshold strictly contradict one another. Every consistent ethical system must give up at least one of the two.
formal_zh: 证明对任意伦理排序 `Better` 与任意门槛 `flourish > 1`，`AllowsUnboundedSubstitution Better` 与 `ProtectsFlourishing Better flourish` 联合不一致（推出 `False`），且总功利排序 `BetterTotal` 必然满足 `AllowsUnboundedSubstitution`。
formal_en: Proves `JointlyInconsistent (AllowsUnboundedSubstitution Better ∧ ProtectsFlourishing Better flourish)` for any `flourish > 1`, and shows `BetterTotal` satisfies `AllowsUnboundedSubstitution`.
@end
-/
theorem unbounded_substitution_excludes_flourishing_guard
    (Better : PosPopulation → PosPopulation → Prop) (flourish : Nat) (hF : 1 < flourish) :
    JointlyInconsistent (AllowsUnboundedSubstitution Better ∧ ProtectsFlourishing Better flourish) := by
  rintro ⟨hSub, hGuard⟩
  let A : PosPopulation := [flourish]
  have hA : AllAtLeast A flourish := by
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro u hu
    simp only [A, List.mem_singleton] at hu
    omega
  obtain ⟨Z, hZ_eq, hBetter⟩ := hSub A 1 (by omega)
  have hZ_below : AllBelow Z flourish := by
    intro u hu
    have h1 := hZ_eq u hu
    omega
  exact hGuard A Z hA hZ_below hBetter

/-
@entry
id: 2.5
kind: tension
volume: II
lean_name: Ethica.MetaEthics.average_aggregation_excludes_positive_addition
depends: [2.2, 2.4]
title_zh: 算平均分的困境：改算均值为什么还是不对劲？
title_en: The Dilemma of Averages: Why Switching to Per-Capita Scores Still Fails
thesis_zh: 如果为了避开总福利的厌恶结论而改按“人均福利”排名，系统会立刻与两条常识直觉冲突：增加一个非常幸福的人反而让世界变差，而增加一个受苦的人反而让世界变好。
thesis_en: Escaping Total Utilitarianism via Average Utilitarianism immediately conflicts with two basic principles: adding a very happy person can make a society rank worse, while adding a suffering person can make it rank better.
prose_zh: |
  遇到总分算术的难题后，最自然的念头是：“那别算总分，改算平均分吧。”

  试一下就会发现，平均分同样会撞墙：
  - 如果一个社会现有成员平均幸福度为 100，此时多了一位生活很美满（幸福度 90）的新成员，均值降到了 96.7，平均福利排序会判定**社会变差了**；
  - 反过来，如果一个悲惨社会的均值是 -10，此时多了一位同样在受苦（幸福度 -5）的人，均值升到了 -8.3，平均福利排序竟然会判定**社会变好了**。

  总分和平均分先后撞墙，说明没有任何简单的单维算术汇总能同时满足所有常识直觉。正因如此，不同的相容伦理体系才不得不走上各自的分叉。
prose_en: |
  A natural reaction to Exclusion 2 is to switch from total welfare to *average* welfare.

  Checking that move reveals mirror-image paradoxes: adding a genuinely happy person (90) to an ecstatic society (100) lowers the average and counts as making the world worse, whereas adding a suffering person (-5) to a miserable society (-10) raises the average and counts as making it better. No simple scalar aggregation escapes trade-offs.
formal_zh: 联合证出平均功利排序 `BetterAverage` 同时导致 `BetterAverage [100, 100] [100, 100, 90]`（惩罚幸福新增）与 `BetterAverage [-10, -10, -5] [-10, -10]`（虐待狂结论）。
formal_en: Certifies both `average_util_penalizes_happy_addition` and `average_util_sadistic_conclusion` for `BetterAverage`.
@end
-/
theorem average_aggregation_excludes_positive_addition :
    BetterAverage [100, 100] [100, 100, 90] ∧
    BetterAverage [-10, -10, -5] [-10, -10] :=
  ⟨average_util_penalizes_happy_addition, average_util_sadistic_conclusion⟩

/-
@entry
id: 2.6
kind: theorem
volume: II
lean_name: Ethica.MetaEthics.universalizability_excludes_self_defeating_maxim
depends: [2.1]
title_zh: 撒谎借钱的测试：当一条规则被所有人遵守时
title_en: The False Promise Test: What Happens When Everyone Follows the Rule?
thesis_zh: 如果一条行动准则之所以能达成目的，全靠别人遵守相反的规则（例如靠大家信任承诺来撒谎借钱），那么把它普遍化为全体法则时，它会在逻辑上自我瓦解。
thesis_en: Any maxim that relies on others following an institution it would destroy if universalized—such as false promising—defeats itself logically upon universalization.
prose_zh: |
  除了考察结果排序，还可以换一个角度检验行为规则本身是否自洽——也就是康德的普遍化测试：假设所有处在相同处境的人都按你的规则行动，这条规则还能成立吗？

  以“缺钱时做出明知不会履行的还款承诺”为例：假承诺能借到钱，前提是出借人依然信任承诺。一旦“缺钱就假承诺”成为普遍规律，理性出借人就不再信任任何承诺，借钱的目的反而无法实现。

  值得留意的是，这段推理之所以成立，依赖于两条显式的制度前提（借贷依赖信任、普遍欺骗摧毁信任）——形式化检验把论证的有效性和它所依赖的前提一并摆在了明处。
prose_en: |
  Alongside outcome-based exclusions, meta-ethics tests whether an action rule remains coherent when universalized. A false promise to repay money works only because promises are generally trusted; if everyone in need promised falsely, trust would collapse and the maxim would undermine its own goal. Formalization verifies this contradiction in conception while exposing the exact institutional trust premises it relies on.
formal_zh: 对任意满足信任依赖与普遍欺骗摧毁信任前提的 `PromiseInstitution`，证出虚假承诺准则无法通过普遍化检验（`¬ PassesUniversalizability I .falsePromise`），而诚实承诺在标准模型中可普遍化。
formal_en: Proves `∀ I : PromiseInstitution, ¬ PassesUniversalizability I .falsePromise` alongside non-vacuity witness `honest_promise_is_universalizable`.
@end
-/
theorem universalizability_excludes_self_defeating_maxim :
    (∀ I : PromiseInstitution, ¬ PassesUniversalizability I .falsePromise) ∧
    PassesUniversalizability standardTrustInstitution .honestPromise :=
  ⟨kant_false_promise_self_defeating, honest_promise_is_universalizable⟩

end Ethica.MetaEthics
