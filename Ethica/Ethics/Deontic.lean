/-
  Ethica.Ethics.Deontic
  ================================
  Standard Deontic Logic (SDL / von Wright's KD system) built on ideal-world semantics.

  Includes both verified normative principles (O → P, consistency) and
  critical exposure of SDL's own paradox (Alf Ross's Paradox, 1941).
-/

import Ethica.Core.Modal

namespace Ethica.Ethics

open Ethica.Core

/-- Standard Deontic Frame: every world `w` has at least one morally ideal alternative `v`. -/
structure DeonticFrame (W : Type u) where
  Ideal  : W → W → Prop
  serial : IsSerial Ideal

section Operators

variable {W : Type u} (F : DeonticFrame W)

/-- Obligation `O p`: `p` holds in all morally ideal alternatives. -/
def Obligatory (p : WorldProp W) : WorldProp W := Box F.Ideal p

/-- Permission `P p`: `p` holds in at least one morally ideal alternative. -/
def Permitted (p : WorldProp W) : WorldProp W := Dia F.Ideal p

/-- Prohibition `F p`: `¬p` is obligatory (`O ¬p`). -/
def Forbidden (p : WorldProp W) : WorldProp W := Obligatory F (mNot p)

end Operators

section SDLTheorems

variable {W : Type u} (F : DeonticFrame W)

/-- Kant's / SDL Principle (Axiom D): Obligation implies Permission (`O p → P p`). -/
theorem ought_implies_permitted (p : WorldProp W) (w : W) :
    Obligatory F p w → Permitted F p w :=
  (axiom_D_iff_serial.mpr F.serial) p w

/-- No irresolvable moral dilemma in SDL: cannot be obliged to do both `p` and `¬p`. -/
theorem no_moral_contradiction (p : WorldProp W) (w : W) :
    ¬ (Obligatory F p w ∧ Obligatory F (mNot p) w) := by
  rintro ⟨hp, hnp⟩
  obtain ⟨v, hI⟩ := F.serial w
  exact hnp v hI (hp v hI)

/-- Interdefinability: `p` is forbidden iff `p` is not permitted (`F p ↔ ¬ P p`). -/
theorem forbidden_iff_not_permitted (p : WorldProp W) (w : W) :
    Forbidden F p w ↔ ¬ Permitted F p w :=
  box_not_iff_not_dia p w

/-- Normative inheritance (Rule RM): valid logical consequence preserves obligation. -/
theorem ought_monotone {p q : WorldProp W} (h : ∀ w, p w → q w) (w : W) :
    Obligatory F p w → Obligatory F q w :=
  box_monotone h w

/--
  [CRITICAL AUDIT — Alf Ross's Paradox (1941)]
  In SDL, `O(mail_letter)` deductively implies `O(mail_letter ∨ burn_letter)`!
  Formally valid in SDL, yet deeply counterintuitive in ordinary moral reasoning
  (one does not discharge the obligation to mail a letter by burning it).
  This theorem exposes why SDL's unrestricted monotonicity requires refinement.
-/
theorem ross_paradox (mailLetter burnLetter : WorldProp W) (w : W) :
    Obligatory F mailLetter w →
    Obligatory F (mOr mailLetter burnLetter) w :=
  ought_monotone F (fun _ h => Or.inl h) w

end SDLTheorems

end Ethica.Ethics
