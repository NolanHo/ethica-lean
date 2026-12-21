/-
  Ethica.Core.Audit
  ==================
  Core meta-logical primitives for elimination and consistency classification:
    - `Countermodel`        : proves a proposed entailment fails (elimination).
    - `JointlyInconsistent` : proves an axiom bundle collapses to `False` (exclusion).
    - `ConsistentWitness`   : proves an axiom bundle is satisfiable (non-empty consistent system).
-/

namespace Ethica.Core

/-- An explicit witness showing that `Premises` can hold while `Conclusion` fails. -/
structure Countermodel (Premises Conclusion : Prop) : Prop where
  premises_hold : Premises
  conclusion_fails : ¬ Conclusion

/-- Existence of a countermodel strictly refutes the entailment `Premises → Conclusion`. -/
theorem Countermodel.refutes {P C : Prop} (cm : Countermodel P C) : ¬ (P → C) :=
  fun h => cm.conclusion_fails (h cm.premises_hold)

/-- An inconsistent axiom bundle: assuming all axioms jointly derives `False`. -/
def JointlyInconsistent (Axioms : Prop) : Prop := ¬ Axioms

/-- A consistency witness: there exists a model of type `α` satisfying `Axioms`. -/
def ConsistentSystem {α : Type u} (Axioms : α → Prop) : Prop :=
  ∃ m : α, Axioms m

end Ethica.Core
