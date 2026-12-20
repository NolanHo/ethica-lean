/-
  Ethica.Ethics.HumeGuillotine
  =======================================
  [VERDICT: REFUTED (IS-OUGHT GAP)]
  David Hume's Guillotine (A Treatise of Human Nature, 1739):
  No purely descriptive ("Is") set of premises can deductively entail
  a non-trivial normative ("Ought") conclusion without a hidden normative bridge premise.

  Formal proof method:
  Given ANY contingent factual proposition `p` (there is a world where `p` is true
  and a world where `p` is false), we construct two valid DeonticFrames `F_ought` and
  `F_forbid` over the EXACT SAME underlying factual world `w` (so every purely factual
  proposition has the exact same truth value at `w`), yet `O p` holds in `F_ought`
  while `¬ O p` (in fact `F p`) holds in `F_forbid`.
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Ethics.Deontic

namespace Ethica.Ethics

open Ethica.Core

/-- A proposition `p` is contingent if it holds at some world and fails at some world. -/
def IsContingent {W : Type u} (p : WorldProp W) : Prop :=
  (∃ wYes, p wYes) ∧ (∃ wNo, ¬ p wNo)

/--
  Construct a valid deontic frame in which a chosen world `wTarget` is the unique moral ideal.
-/
def constantIdealFrame {W : Type u} (wTarget : W) : DeonticFrame W where
  Ideal := fun _ v => v = wTarget
  serial := fun _ => ⟨wTarget, rfl⟩

/--
  [HUME'S GUILLOTINE — SEMANTIC INDEPENDENCE THEOREM]
  Let `FactualPremises : W → Prop` be ANY conjunction of purely descriptive ("Is") statements
  that depend solely on the factual state of world `w` (and NOT on the deontic ideal relation).
  If `FactualPremises w` holds at some world `w`, and `p` is a contingent proposition,
  then it is IMPOSSIBLE that `FactualPremises` deductively entails `Obligatory F p`
  across all valid deontic frames `F`.
-/
/-
@entry
id: A4
kind: refutation
volume: A
lean_name: Ethica.Ethics.hume_guillotine
depends: []
title_zh: 休谟铡刀：再多的“事实上如此”，也推不出“你应该这样”
title_en: Hume's Guillotine: No Pile of Facts Ever Forces an "Ought"
thesis_zh: 只描述世界“是什么样”，永远无法靠纯逻辑推出人“应该怎么做”——任何道德结论背后，都一定藏着至少一条价值选择。
thesis_en: Describing how the world *is* can never by pure logic deduce how we *ought* to act; every moral conclusion relies on at least one value premise.
prose_zh: |
  人们在争论道德问题时，常常喜欢搬出“自然界就是弱肉强食”或“历史上一直如此”当作理由，仿佛事实本身就能自动命令我们该怎么做。

  十八世纪哲学家大卫·休谟犀利地切开了这条偷渡通道：他在无数道德著作里发现，作者前面几页都在写“这是……、那是……”，突然笔锋一转写成了“应该……、不应该……”，却从没解释这两者是怎么连起来的。

  我们用计算机严格验证了这一点：哪怕把现实世界的所有客观事实完全冻结不变，人们依然可以合乎逻辑地建立起两套截然相反的规范标准——一套要求去做某件事，另一套禁止去做同一件事。正因为如此，本体系第二卷从一开始就坦诚写明自己的两条价值公理，绝不拿“事实”假装“应当”。
prose_en: |
  Debates about ethics constantly try to smuggle values out of facts—"that's just how nature works," or "it's always been done this way."

  David Hume exposed the leap from *is* to *ought*. Lean verifies this semantic gap directly: holding every factual truth completely fixed, two equally consistent normative systems can still command opposite duties. That is why Volume II declares its starting values in plain sight.
formal_zh: 冻结事实世界 `w` 的全部描述性前提 `FactualPremises w`，对任意偶然命题 `p`，构造两个合法道义框架 `F1`、`F2` 分别满足 `Obligatory F1 p w` 与 `Forbidden F2 p w`，证伪纯事实向规范应当的普遍蕴含。
formal_en: Semantic independence theorem: keeping all descriptive premises at `w` identical, two valid `DeonticFrame`s yield `Obligatory F1 p w` and `Forbidden F2 p w` for any contingent `p`.
@end
-/
theorem hume_guillotine {W : Type u}
    (FactualPremises : WorldProp W)
    (p : WorldProp W)
    (w : W)
    (hFacts : FactualPremises w)
    (hCont : IsContingent p) :
    ¬ (∀ (F : DeonticFrame W), FactualPremises w → Obligatory F p w) := by
  intro hNaturalisticFallacy
  obtain ⟨_, ⟨wNo, hnp⟩⟩ := hCont
  let F_forbid : DeonticFrame W := constantIdealFrame wNo
  have hOught : Obligatory F_forbid p w := hNaturalisticFallacy F_forbid hFacts
  exact hnp (hOught wNo rfl)

/--
  Stronger Two-Model Version:
  Keeping the factual world `w` completely frozen (identical `Is` facts),
  there exist two valid deontic frames where one commands `O p` and the other forbids `F p`.
-/
theorem hume_two_deontic_models {W : Type u}
    (p : WorldProp W) (w : W) (hCont : IsContingent p) :
    ∃ (F1 F2 : DeonticFrame W), Obligatory F1 p w ∧ Forbidden F2 p w := by
  obtain ⟨⟨wYes, hp⟩, ⟨wNo, hnp⟩⟩ := hCont
  refine ⟨constantIdealFrame wYes, constantIdealFrame wNo, ?_, ?_⟩
  · intro v hv; subst hv; exact hp
  · intro v hv; subst hv; exact hnp

end Ethica.Ethics
