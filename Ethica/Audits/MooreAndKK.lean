/-
  Ethica.Epistemology.MooreAndKK
  =========================================
  [VERDICT: VERIFIED + REFUTED (BOUNDARY AUDIT)]
  1. Moore's Paradox: `p ∧ ¬ K p` is semantically satisfiable (can be true),
     yet epistemically unknowable (`¬ K(p ∧ ¬ K p)`).
  2. Williamson's Anti-Luminosity / KK Principle Audit (2000):
     - Verified: KK (`K p → K K p`) holds if and only if epistemic accessibility is transitive.
     - Refuted (Countermodel): Under margin-of-error perception (reflexive & symmetric,
       but NON-transitive), an agent can know `p` without knowing that they know `p`.
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Epistemology.Basic

namespace Ethica.Epistemology

open Ethica.Core

/-! ### Part 1: Moore's Paradox (True yet Unknowable) -/

/--
  A minimal 2-world model demonstrating that Moore's sentence `p ∧ ¬ K p`
  is genuinely satisfiable (not a logical contradiction), even though it can never be known.
-/
theorem moore_sentence_satisfiable :
    ∃ (W : Type) (R : W → W → Prop) (p : WorldProp W) (w : W),
      IsReflexive R ∧ p w ∧ ¬ Box R p w := by
  refine ⟨Bool, fun _ _ => True, fun b => b = true, true, fun _ => trivial, rfl, ?_⟩
  intro hBox
  have h := hBox false trivial
  exact Bool.noConfusion h

/-- Yet in ANY reflexive Kripke frame, no agent can know Moore's sentence `p ∧ ¬ K p`. -/
theorem moore_sentence_never_known {W : Type u} {R : W → W → Prop}
    (hRefl : IsReflexive R) (p : WorldProp W) (w : W) :
    ¬ Box R (mAnd p (mNot (Box R p))) w := by
  intro hK
  have hKp : Box R p w := ((box_and_iff p (mNot (Box R p)) w).mp hK).1
  have hKnKp : Box R (mNot (Box R p)) w := ((box_and_iff p (mNot (Box R p)) w).mp hK).2
  exact (axiom_T_iff_reflexive.mpr hRefl _ w hKnKp) hKp

/-! ### Part 2: Timothy Williamson's Margin-of-Error Refutation of the KK Principle -/

/--
  Three discrete height/color states (e.g. a tree's height in inches: 100, 101, 102).
  Perception has a margin of error of ±1: adjacent states are indistinguishable,
  but `h100` and `h102` ARE distinguishable.
-/
inductive HeightWorld where
  | h100
  | h101
  | h102
  deriving DecidableEq

/-- Indistinguishability with margin of error ±1: reflexive and symmetric, NOT transitive. -/
def marginRel : HeightWorld → HeightWorld → Prop
  | .h100, .h100 => True
  | .h100, .h101 => True
  | .h101, .h100 => True
  | .h101, .h101 => True
  | .h101, .h102 => True
  | .h102, .h101 => True
  | .h102, .h102 => True
  | _,     _     => False

theorem marginRel_refl : IsReflexive marginRel := by
  intro w; cases w <;> trivial

theorem marginRel_symm : IsSymmetric marginRel := by
  intro w v h; cases w <;> cases v <;> exact h

/-- Proposition: "The tree is shorter than 102 inches" (true at h100 and h101, false at h102). -/
def under102 : WorldProp HeightWorld
  | .h100 => True
  | .h101 => True
  | .h102 => False

/--
  [REFUTATION OF UNCONDITIONAL KK PRINCIPLE]
  At `h100`, the agent KNOWS `under102` (both indistinguishable worlds `h100, h101` satisfy it),
  yet the agent does NOT know that they know `under102`
  (because `h101` is indistinguishable from `h100`, and at `h101`, `h102` is indistinguishable!).
-/
theorem kk_countermodel_margin_of_error :
    Countermodel
      (Box marginRel under102 .h100)
      (Box marginRel (Box marginRel under102) .h100) where
  premises_hold := by
    intro v hv
    cases v
    · trivial
    · trivial
    · exact False.elim hv
  conclusion_fails := by
    intro hKK
    exact hKK .h101 trivial .h102 trivial

/-- Therefore, Reflexivity + Symmetry alone CANNOT entail the KK principle. -/
/-
@entry
id: A3
kind: refutation
volume: A
lean_name: Ethica.Epistemology.kk_fails_without_transitivity
depends: []
title_zh: 看得清大树，却看不清自己“看得多准”
title_en: Seeing the Tree Clearly Without Seeing Your Own Margin of Error
thesis_zh: 只要我们的感官存在微小误差，“只要我知道，我就一定知道自己知道”这条经典信念就会轰然失效。
thesis_en: As soon as perception has even a tiny margin of error, the classic idea that "knowing guarantees knowing that you know" breaks down.
prose_zh: |
  很多人直觉地觉得，自己的内心像一间灯火通明的玻璃房：我如果知道一件事，我当然也清清楚楚地知道“我知道这件事”。

  当代哲学家威廉姆森用一个极简单的估高实验打破了这个神话：假设你目测一棵树的高度有一英寸的误差。当树高 100 英寸时，你能确定“它不到 102 英寸”（因为 100 和 101 都不到 102）；但你无法确定“自己知道它不到 102 英寸”，因为在你的眼睛里，它也可能是 101 英寸，而站在 101 英寸的角度看，102 英寸已经在你的误差盲区里了。

  这个清晰的三步反例，正是第一卷《认知谦逊定理》的直接来源。
prose_en: |
  We like to imagine our minds are transparent: whenever we know something, we surely know that we know it.

  Timothy Williamson dismantled this picture with a simple margin-of-error chain: if your eyes cannot distinguish heights differing by 1 inch, a 100-inch tree lets you know "it is under 102 inches," yet prevents you from knowing *that you know* it (since 101 inches looks identical, and from 101 inches, 102 is indistinguishable).
formal_zh: 构造 3-状态误差链 `HeightWorld`（自反、对称但非传递），证出在 `h100` 处 `Box marginRel under102` 成立而 `Box marginRel (Box marginRel under102)` 不成立，从而证伪无条件 KK 原理。
formal_en: Explicit 3-world reflexive, symmetric, non-transitive countermodel refuting unconditional `K p → K K p`.
@end
-/
theorem kk_fails_without_transitivity :
    ¬ (∀ p w, Box marginRel p w → Box marginRel (Box marginRel p) w) := by
  intro hKK
  exact kk_countermodel_margin_of_error.refutes (hKK under102 .h100)

end Ethica.Epistemology
