/-
  Ethica.Core.Audit
  ============================
  Verification primitives for the "Falsify-and-Verify" (去伪求真) philosophical framework.

  Every philosophical thesis in this repository falls into one of three audited verdicts:
  1. `Verified`   : Deductively proved from explicit axioms (zero hidden assumptions).
  2. `Refuted`    : Disproved via an explicit semantic countermodel (`Countermodel`).
  3. `Tension`    : A set of individually plausible axioms jointly derives `False`
                    (or an unacceptable collapse), forcing explicit revision of at least one axiom.
-/

namespace Ethica.Core

/-- An explicit witness showing that `Premises` can hold while `Conclusion` fails. -/
structure Countermodel (Premises Conclusion : Prop) : Prop where
  premises_hold : Premises
  conclusion_fails : ¬ Conclusion

/-- Existence of a countermodel strictly refutes the entailment `Premises → Conclusion`. -/
theorem Countermodel.refutes {P C : Prop} (cm : Countermodel P C) : ¬ (P → C) :=
  fun h => cm.conclusion_fails (h cm.premises_hold)

/-- An inconsistent axiom bundle: if all axioms hold simultaneously, contradiction follows. -/
def JointlyInconsistent (Axioms : Prop) : Prop := ¬ Axioms

end Ethica.Core
