/-
  Ethica.Epistemology.Basic
  ====================================
  Multi-agent Epistemic (S5) and Doxastic (KD45) Logic built on Kripke semantics.
-/

import Ethica.Core.Modal

namespace Ethica.Epistemology

open Ethica.Core

/-- A multi-agent epistemic-doxastic frame over worlds `W`. -/
structure EpistemicFrame (W : Type u) (Agent : Type v) where
  /-- Epistemic indistinguishability relation `~_a` for Knowledge `K_a`. -/
  KRel : Agent → W → W → Prop
  /-- Doxastic accessibility relation for Belief `B_a`. -/
  BRel : Agent → W → W → Prop

/-- Knowledge operator `K_a p`: `p` holds in all worlds indistinguishable to agent `a`. -/
def Knows {W : Type u} {Agent : Type v} (F : EpistemicFrame W Agent) (a : Agent)
    (p : WorldProp W) : WorldProp W :=
  Box (F.KRel a) p

/-- Belief operator `B_a p`: `p` holds in all worlds compatible with agent `a`'s beliefs. -/
def Believes {W : Type u} {Agent : Type v} (F : EpistemicFrame W Agent) (a : Agent)
    (p : WorldProp W) : WorldProp W :=
  Box (F.BRel a) p

/-- Epistemic possibility `◇_a p`: agent `a` does not know `¬p`. -/
def EpistemicPoss {W : Type u} {Agent : Type v} (F : EpistemicFrame W Agent) (a : Agent)
    (p : WorldProp W) : WorldProp W :=
  Dia (F.KRel a) p

/-- Standard S5 knowledge frame: each agent's epistemic relation is an equivalence relation. -/
structure S5Epistemic (W : Type u) (Agent : Type v) extends EpistemicFrame W Agent where
  k_refl  : ∀ a, IsReflexive (KRel a)
  k_trans : ∀ a, IsTransitive (KRel a)
  k_symm  : ∀ a, IsSymmetric (KRel a)

/-- Standard KD45 rational belief frame: serial, transitive, and Euclidean. -/
structure KD45Doxastic (W : Type u) (Agent : Type v) extends EpistemicFrame W Agent where
  b_serial : ∀ a, IsSerial (BRel a)
  b_trans  : ∀ a, IsTransitive (BRel a)
  b_euclid : ∀ a, IsEuclidean (BRel a)

section S5Properties

variable {W : Type u} {Agent : Type v} (M : S5Epistemic W Agent)

/-- Veridicality (Axiom T): knowledge implies truth (`K_a p → p`). -/
theorem knowledge_implies_truth (a : Agent) (p : WorldProp W) (w : W) :
    Knows M.toEpistemicFrame a p w → p w :=
  (axiom_T_iff_reflexive.mpr (M.k_refl a)) p w

/-- Positive Introspection (KK / Axiom 4): knowing implies knowing that one knows. -/
theorem positive_introspection (a : Agent) (p : WorldProp W) (w : W) :
    Knows M.toEpistemicFrame a p w →
    Knows M.toEpistemicFrame a (Knows M.toEpistemicFrame a p) w :=
  (axiom_4_iff_transitive.mpr (M.k_trans a)) p w

/-- Negative Introspection (Axiom 5): not knowing implies knowing that one does not know. -/
theorem negative_introspection (a : Agent) (p : WorldProp W) (w : W) :
    ¬ Knows M.toEpistemicFrame a p w →
    Knows M.toEpistemicFrame a (mNot (Knows M.toEpistemicFrame a p)) w :=
  axiom_5_neg_of_euclidean
    (isEuclidean_of_symm_trans (M.KRel a) (M.k_symm a) (M.k_trans a)) p w

end S5Properties

section KD45Properties

variable {W : Type u} {Agent : Type v} (M : KD45Doxastic W Agent)

/-- Rational Belief Consistency (Axiom D): a rational agent cannot believe both `p` and `¬p`. -/
theorem belief_consistency (a : Agent) (p : WorldProp W) (w : W) :
    ¬ (Believes M.toEpistemicFrame a p w ∧ Believes M.toEpistemicFrame a (mNot p) w) := by
  rintro ⟨hp, hnp⟩
  obtain ⟨v, hR⟩ := M.b_serial a w
  exact hnp v hR (hp v hR)

/-- Doxastic Positive Introspection: `B_a p → B_a B_a p`. -/
theorem belief_pos_introspection (a : Agent) (p : WorldProp W) (w : W) :
    Believes M.toEpistemicFrame a p w →
    Believes M.toEpistemicFrame a (Believes M.toEpistemicFrame a p) w :=
  (axiom_4_iff_transitive.mpr (M.b_trans a)) p w

end KD45Properties

section CommonKnowledge

variable {W : Type u} {Agent : Type v}

/-- Group reachability: finite non-empty chain of epistemic steps by any agents in the group. -/
inductive GroupReach (F : EpistemicFrame W Agent) : W → W → Prop
  | step {a : Agent} {w v : W} : F.KRel a w v → GroupReach F w v
  | trans {w v u : W} : GroupReach F w v → GroupReach F v u → GroupReach F w u

/-- Everyone knows `p` (`E p`): every agent knows `p`. -/
def EveryoneKnows (F : EpistemicFrame W Agent) (p : WorldProp W) : WorldProp W :=
  fun w => ∀ a, Knows F a p w

/-- Common Knowledge (`C p`): `p` holds at all group-reachable worlds. -/
def CommonKnowledge (F : EpistemicFrame W Agent) (p : WorldProp W) : WorldProp W :=
  Box (GroupReach F) p

/-- Fixed-point theorem of Common Knowledge: `C p → E p ∧ E (C p)`. -/
theorem commonKnowledge_unfold (F : EpistemicFrame W Agent) (p : WorldProp W) (w : W) :
    CommonKnowledge F p w →
    EveryoneKnows F p w ∧ EveryoneKnows F (CommonKnowledge F p) w := by
  intro hC
  constructor
  · intro a v hR
    exact hC v (GroupReach.step hR)
  · intro a v hR u hReach
    exact hC u (GroupReach.trans (GroupReach.step hR) hReach)

end CommonKnowledge

end Ethica.Epistemology
