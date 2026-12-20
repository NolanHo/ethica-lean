/-
  Ethica.Core.Modal
  ============================
  Kripke possible-world semantics shared across Epistemic Logic and Deontic Ethics.
  Zero external dependencies (pure Lean 4 core).
-/

namespace Ethica.Core

/-- A proposition evaluated across possible worlds `W`. -/
abbrev WorldProp (W : Type u) := W → Prop

section Connectives

variable {W : Type u}

def mNot (p : WorldProp W) : WorldProp W := fun w => ¬ p w
def mAnd (p q : WorldProp W) : WorldProp W := fun w => p w ∧ q w
def mOr  (p q : WorldProp W) : WorldProp W := fun w => p w ∨ q w
def mImp (p q : WorldProp W) : WorldProp W := fun w => p w → q w
def mIff (p q : WorldProp W) : WorldProp W := fun w => p w ↔ q w
def mTop : WorldProp W := fun _ => True
def mBot : WorldProp W := fun _ => False

end Connectives

section ModalOperators

variable {W : Type u}

/-- Universal modal operator `□`: holds at `w` iff `p` holds at all `R`-accessible worlds. -/
def Box (R : W → W → Prop) (p : WorldProp W) : WorldProp W :=
  fun w => ∀ v, R w v → p v

/-- Existential modal operator `◇`: holds at `w` iff `p` holds at some `R`-accessible world. -/
def Dia (R : W → W → Prop) (p : WorldProp W) : WorldProp W :=
  fun w => ∃ v, R w v ∧ p v

/-- A proposition is globally valid across all worlds. -/
def Valid (p : WorldProp W) : Prop := ∀ w, p w

end ModalOperators

section FrameProperties

variable {W : Type u} (R : W → W → Prop)

def IsReflexive  : Prop := ∀ w, R w w
def IsSerial     : Prop := ∀ w, ∃ v, R w v
def IsTransitive : Prop := ∀ w v u, R w v → R v u → R w u
def IsSymmetric  : Prop := ∀ w v, R w v → R v w
def IsEuclidean  : Prop := ∀ w v u, R w v → R w u → R v u

theorem isSerial_of_isReflexive (h : IsReflexive R) : IsSerial R :=
  fun w => ⟨w, h w⟩

theorem isEuclidean_of_symm_trans (hs : IsSymmetric R) (ht : IsTransitive R) : IsEuclidean R :=
  fun _ v u hwv hwu => ht v _ u (hs _ v hwv) hwu

end FrameProperties

section CorrespondenceTheorems

variable {W : Type u} {R : W → W → Prop}

/-- Distribution Axiom (K): `□(p → q) → (□p → □q)`. Valid on all Kripke frames. -/
theorem axiom_K (p q : WorldProp W) (w : W) :
    Box R (mImp p q) w → Box R p w → Box R q w :=
  fun hpq hp v hR => hpq v hR (hp v hR)

/-- Necessitation Rule (Nec): if `p` holds everywhere, then `□p` holds everywhere. -/
theorem necessitation (p : WorldProp W) (h : Valid p) : Valid (Box R p) :=
  fun _ v _ => h v

/-- Monotonicity (Rule RM): valid implication lifts under `□`. -/
theorem box_monotone {p q : WorldProp W} (h : ∀ w, p w → q w) :
    ∀ w, Box R p w → Box R q w :=
  fun _ hp v hR => h v (hp v hR)

/-- `□` distributes over conjunction in both directions. -/
theorem box_and_iff (p q : WorldProp W) (w : W) :
    Box R (mAnd p q) w ↔ Box R p w ∧ Box R q w := by
  constructor
  · intro h
    exact ⟨fun v hR => (h v hR).1, fun v hR => (h v hR).2⟩
  · rintro ⟨hp, hq⟩ v hR
    exact ⟨hp v hR, hq v hR⟩

/-- Duality between `□` and `◇` (classical). -/
theorem not_box_iff_dia_not (p : WorldProp W) (w : W) :
    ¬ Box R p w ↔ Dia R (mNot p) w := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnd
    apply h
    intro v hR
    apply Classical.byContradiction
    intro hnp
    exact hnd ⟨v, hR, hnp⟩
  · rintro ⟨v, hR, hnp⟩ hb
    exact hnp (hb v hR)

theorem box_not_iff_not_dia (p : WorldProp W) (w : W) :
    Box R (mNot p) w ↔ ¬ Dia R p w := by
  constructor
  · intro hb ⟨v, hR, hp⟩
    exact hb v hR hp
  · intro hnd v hR hp
    exact hnd ⟨v, hR, hp⟩

/-- Axiom T (`□p → p`) holds iff `R` is reflexive. -/
theorem axiom_T_iff_reflexive :
    (∀ p : WorldProp W, ∀ w, Box R p w → p w) ↔ IsReflexive R := by
  constructor
  · intro hT w
    exact hT (fun v => R w v) w (fun _ hR => hR)
  · intro hrefl p w hb
    exact hb w (hrefl w)

/-- Axiom D (`□p → ◇p`) holds iff `R` is serial. -/
theorem axiom_D_iff_serial :
    (∀ p : WorldProp W, ∀ w, Box R p w → Dia R p w) ↔ IsSerial R := by
  constructor
  · intro hD w
    obtain ⟨v, hR, _⟩ := hD mTop w (fun _ _ => trivial)
    exact ⟨v, hR⟩
  · intro hser p w hb
    obtain ⟨v, hR⟩ := hser w
    exact ⟨v, hR, hb v hR⟩

/-- Axiom 4 (`□p → □□p`) holds iff `R` is transitive. -/
theorem axiom_4_iff_transitive :
    (∀ p : WorldProp W, ∀ w, Box R p w → Box R (Box R p) w) ↔ IsTransitive R := by
  constructor
  · intro h4 w v u hwv hvu
    have hb : Box R (fun x => R w x) w := fun _ hR => hR
    exact h4 (fun x => R w x) w hb v hwv u hvu
  · intro htrans p w hb v hwv u hvu
    exact hb u (htrans w v u hwv hvu)

/-- Axiom 5 (`◇p → □◇p`) holds iff `R` is Euclidean. -/
theorem axiom_5_iff_euclidean :
    (∀ p : WorldProp W, ∀ w, Dia R p w → Box R (Dia R p) w) ↔ IsEuclidean R := by
  constructor
  · intro h5 w v u hwv hwu
    have hdia : Dia R (fun x => x = u) w := ⟨u, hwu, rfl⟩
    obtain ⟨x, hvx, hxu⟩ := h5 (fun x => x = u) w hdia v hwv
    rw [← hxu]
    exact hvx
  · intro heuc p w ⟨u, hwu, hpu⟩ v hwv
    exact ⟨u, heuc w v u hwv hwu, hpu⟩

/-- Negative introspection form of Axiom 5 (`¬□p → □¬□p`) on Euclidean frames. -/
theorem axiom_5_neg_of_euclidean (heuc : IsEuclidean R) (p : WorldProp W) (w : W) :
    ¬ Box R p w → Box R (mNot (Box R p)) w := by
  intro hnb v hwv hbv
  rw [not_box_iff_dia_not] at hnb
  obtain ⟨u, hwu, hnpu⟩ := hnb
  exact hnpu (hbv u (heuc w v u hwv hwu))

end CorrespondenceTheorems

end Ethica.Core
