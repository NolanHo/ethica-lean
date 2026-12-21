/-
  Ethica.Ethics.ChisholmParadox
  ========================================
  [VERDICT: REFUTED (SDL) -> VERIFIED (DYADIC PREFERENCE MODEL)]
  Roderick Chisholm's Contrary-to-Duty (CTD) Paradox (1963):

  Four completely intuitive common-sense moral statements:
    (1) It ought to be that John helps his neighbors:            `O(help)`
    (2) It ought to be that if he helps, he tells them:          `O(help → tell)`
    (3) If he does NOT help, he ought NOT tell them he's coming: `¬help → O(¬tell)`
    (4) In fact, John does NOT help his neighbors:               `¬help`

  Part 1 [去伪 / Refutation]:
    In Standard Deontic Logic (SDL), (1)-(4) jointly derive `False`!
    Thus SDL is formally inadequate for reasoning about sub-ideal ("violation") obligations.

  Part 2 [求真 / Reconstruction]:
    Moving to a Dyadic / Preference-based Deontic Logic `O(q | c)` ("q holds in all best
    c-worlds"), we build an explicit 4-world model proving all four statements are
    simultaneously TRUE and consistent!
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Ethics.Deontic

namespace Ethica.Ethics

open Ethica.Core

/-! ### Part 1: Refutation of Standard Deontic Logic (SDL) -/

/--
  [CHISHOLM'S PARADOX IN SDL]
  The four Chisholm premises are jointly inconsistent in ANY Standard Deontic Frame `F`.
-/
theorem chisholm_paradox_sdl_inconsistent {W : Type u} (F : DeonticFrame W)
    (help tell : WorldProp W) (w : W) :
    JointlyInconsistent
      (Obligatory F help w ∧
       Obligatory F (mImp help tell) w ∧
       (¬ help w → Obligatory F (mNot tell) w) ∧
       ¬ help w) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hO_tell : Obligatory F tell w := axiom_K help tell w h2 h1
  have hO_not_tell : Obligatory F (mNot tell) w := h3 h4
  exact no_moral_contradiction F tell w ⟨hO_tell, hO_not_tell⟩

/-! ### Part 2: Reconstruction via Dyadic (Preference-Based) Deontic Logic -/

/--
  A finite preference model over worlds `W`, scored by moral rank (higher = morally better).
-/
structure PreferenceModel (W : Type u) where
  rank : W → Nat

/--
  Dyadic Conditional Obligation `O(q | cond)`:
  Among all worlds satisfying `cond`, every maximally ranked world satisfies `q`.
-/
def DyadicOught {W : Type u} (M : PreferenceModel W)
    (q cond : WorldProp W) : Prop :=
  ∀ v, cond v → (∀ u, cond u → M.rank u ≤ M.rank v) → q v

/-- Unconditional obligation in preference semantics: `O(q | ⊤)`. -/
def PrefOught {W : Type u} (M : PreferenceModel W) (q : WorldProp W) : Prop :=
  DyadicOught M q mTop

/-- The 4 possible worlds of Chisholm's neighbor scenario. -/
inductive NeighborWorld where
  | help_and_tell      -- Best (rank 3): helps and informs
  | noHelp_and_noTell  -- Sub-ideal / CTD best (rank 2): doesn't help, honestly doesn't mislead
  | help_and_noTell    -- Rank 1: helps unexpectedly without telling
  | noHelp_and_tell    -- Worst (rank 0): lies about coming and fails to help
  deriving DecidableEq

def chisholmModel : PreferenceModel NeighborWorld where
  rank
    | .help_and_tell     => 3
    | .noHelp_and_noTell => 2
    | .help_and_noTell   => 1
    | .noHelp_and_tell   => 0

def nHelp : WorldProp NeighborWorld
  | .help_and_tell | .help_and_noTell => True
  | .noHelp_and_noTell | .noHelp_and_tell => False

def nTell : WorldProp NeighborWorld
  | .help_and_tell | .noHelp_and_tell => True
  | .help_and_noTell | .noHelp_and_noTell => False

/--
  [VERIFIED RECONSTRUCTION]
  In Dyadic Preference Semantics, all four Chisholm norms + the actual violation world
  `noHelp_and_noTell` hold simultaneously without contradiction!
-/
theorem chisholm_consistent_in_dyadic_logic :
    PrefOught chisholmModel nHelp ∧
    DyadicOught chisholmModel nTell nHelp ∧
    DyadicOught chisholmModel (mNot nTell) (mNot nHelp) ∧
    ¬ nHelp .noHelp_and_noTell := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) O(help): best overall world has rank 3 (`help_and_tell`)
    intro v _ hmax
    have h3 : 3 ≤ chisholmModel.rank v := hmax .help_and_tell trivial
    cases v <;> simp [chisholmModel, nHelp] at h3 ⊢
  · -- (2) O(tell | help): best `help`-world has rank 3 (`help_and_tell`)
    intro v hv hmax
    have h3 : 3 ≤ chisholmModel.rank v := hmax .help_and_tell trivial
    cases v <;> simp [chisholmModel, nHelp, nTell] at hv h3 ⊢
  · -- (3) O(¬tell | ¬help): best `¬help`-world has rank 2 (`noHelp_and_noTell`)
    intro v hv hmax
    have h2 : 2 ≤ chisholmModel.rank v := hmax .noHelp_and_noTell (by simp [mNot, nHelp])
    cases v <;> simp [chisholmModel, nHelp, nTell, mNot] at hv h2 ⊢
  · -- (4) Actual world: John does not help
    simp [nHelp]

end Ethica.Ethics
