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
