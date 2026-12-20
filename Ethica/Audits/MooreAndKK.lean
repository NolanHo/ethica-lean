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
title_zh: Williamson 反例：有限误差下 KK 原理失效
title_en: Williamson's Margin-of-Error Refutation of the KK Principle
statement_zh: 构造 ±1 感官误差的 3-世界链（自反、对称但不传递），证明主体可以知道 `p` 却不知道自己知道 `p`（`K p ⊬ K K p`）。
statement_en: A reflexive, symmetric, non-transitive margin-of-error chain proves that knowing `p` does not unconditionally entail knowing that one knows `p`.
commentary_zh: |
  这一反模型打破了笛卡尔式“心灵绝对透明”的神话，直接成为本体系第一卷《认知谦逊定理（E1.3）》的历史依据。
commentary_en: |
  This countermodel dismantles Cartesian luminosity and directly grounds Volume I's Theorem of Epistemic Humility (E1.3).
@end
-/
theorem kk_fails_without_transitivity :
    ¬ (∀ p w, Box marginRel p w → Box marginRel (Box marginRel p) w) := by
  intro hKK
  exact kk_countermodel_margin_of_error.refutes (hKK under102 .h100)

end Ethica.Epistemology
