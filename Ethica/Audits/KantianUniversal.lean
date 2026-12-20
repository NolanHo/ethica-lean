/-
  Ethica.Ethics.KantianUniversal
  =========================================
  [VERDICT: VERIFIED WITH EXPLICIT BRIDGE AXIOM AUDIT]
  Immanuel Kant, *Groundwork of the Metaphysics of Morals* (1785), Section II:
  First Formulation of the Categorical Imperative (Formula of Universal Law)
  applied to the **False Promise** case.

  Philosophical Audit Value:
  Lean not only verifies Kant's deduction ("universalizing false promises destroys the
  institution of promising, making the maxim self-defeating — a Contradiction in Conception"),
  it also makes EXPLICIT the rational-institution bridge premise Kant relies on:
  rational lenders do not extend credit under a known universal law of non-repayment.
-/

namespace Ethica.Ethics

/-- Abstract policy / maxim adopted by an agent when in financial need. -/
inductive LoanMaxim where
  | honestPromise  -- Only promise when intending to repay
  | falsePromise   -- Promise to repay with no intention to repay
  deriving DecidableEq

/--
  Model of the social institution of promising under a universalized law.
  `UniversalPolicy` specifies the maxim followed by ALL rational agents in need.
-/
structure PromiseInstitution where
  /-- Whether lenders trust promises when every needy agent follows `m`. -/
  lendersTrust : LoanMaxim → Prop
  /-- Whether a needy agent can obtain money via a promise under universal law `m`. -/
  promiseSucceeds : LoanMaxim → Prop
  /--
    [Bridge Premise 1 — Institutional Dependency]
    A promise can secure a loan ONLY IF lenders trust promises.
  -/
  success_requires_trust : ∀ m, promiseSucceeds m → lendersTrust m
  /--
    [Bridge Premise 2 — Rational Credibility Breakdown]
    If it is a universal law that EVERY needy agent makes false promises without
    repaying, rational lenders cannot trust promises (`¬ lendersTrust .falsePromise`).
  -/
  universal_deception_destroys_trust : ¬ lendersTrust .falsePromise

/--
  A maxim passes Kant's *Contradiction in Conception* test if its intended end
  remains coherently achievable when universalized as a law of nature.
-/
def PassesUniversalizability (I : PromiseInstitution) (m : LoanMaxim) : Prop :=
  I.promiseSucceeds m

/--
  [KANT'S FALSE PROMISE THEOREM — CONTRADICTION IN CONCEPTION]
  In any rational `PromiseInstitution`, the maxim of making a false promise to
  escape financial distress FAILS the universalizability test: universalizing it
  logically destroys the very condition of its own success.
-/
/-
@entry
id: A7
kind: theorem
volume: A
lean_name: Ethica.Ethics.kant_false_promise_self_defeating
depends: []
title_zh: 康德普遍法则审计：虚假承诺的构想矛盾与制度桥接前提
title_en: Kant's Formula of Universal Law: False Promise & Bridge Premise Audit
statement_zh: 在理性信任制度中，将“缺钱时做出虚假承诺”普遍化为自然法则，将摧毁承诺赖以生效的信任机制，导致该准则在逻辑上自我挫败。
statement_en: Universalizing false promises destroys the trust institution on which promising depends, rendering the maxim logically self-defeating.
commentary_zh: |
  Lean 的形式化不仅证实了康德论证的演绎有效性，也诚实地把康德暗含的两条制度桥接前提（信任依赖性与理性信用崩溃）暴露在结构体字段中。
commentary_en: |
  Lean certifies Kant's deduction while surfacing the exact institutional bridge premises required for the contradiction in conception to go through.
@end
-/
theorem kant_false_promise_self_defeating (I : PromiseInstitution) :
    ¬ PassesUniversalizability I .falsePromise := by
  intro hSucceeds
  have hTrust : I.lendersTrust .falsePromise :=
    I.success_requires_trust .falsePromise hSucceeds
  exact I.universal_deception_destroys_trust hTrust

/--
  Consistency Check (Non-Vacuity):
  Unlike false promising, `honestPromise` CAN pass universalizability without contradiction.
-/
def standardTrustInstitution : PromiseInstitution where
  lendersTrust
    | .honestPromise => True
    | .falsePromise  => False
  promiseSucceeds
    | .honestPromise => True
    | .falsePromise  => False
  success_requires_trust := fun m h => by cases m <;> exact h
  universal_deception_destroys_trust := fun h => h

theorem honest_promise_is_universalizable :
    PassesUniversalizability standardTrustInstitution .honestPromise :=
  trivial

end Ethica.Ethics
