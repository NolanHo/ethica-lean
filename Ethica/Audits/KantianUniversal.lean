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
title_zh: 康德的撒谎借钱测试：如果人人都靠假承诺借钱，承诺本身就会消失
title_en: Kant's False Promise Test: Universal Deception Destroys Promising Itself
thesis_zh: 当你想在缺钱时靠“明知不会还的承诺”借钱，只要问一句“如果天下人缺钱时都这么干会怎样”，你就会发现这套打算从逻辑上把自己毁掉了。
thesis_en: If everyone in financial need made promises with no intention of repaying, nobody would trust a promise anymore—making the scheme defeat its own purpose.
prose_zh: |
  康德提出过一条非常著名的道德试金石：做一件事之前，想象一下“如果全人类遇到同样情况都按我的规矩办，这个世界还能运转吗？”

  拿“缺钱时撒谎承诺一定还钱”来做测试：假承诺之所以能骗到钱，前提是别人还相信“承诺是有分量的”。可一旦“缺钱就撒谎”变成人人遵守的普遍规律，所有出借人都会立刻明白承诺是一纸空文，再也没有人会借钱给你。

  你用来占便宜的规则，在普遍化之后亲手摧毁了它自己赖以成功的土壤。有趣的是，用计算机验证康德的这段推理时，机器还顺手帮我们把康德隐藏的两条社会制度前提（借贷依赖信任、普遍欺骗摧毁信任）清清楚楚地摆到了桌面上。
prose_en: |
  Immanuel Kant offered a famous test for any rule of action: imagine it became a universal law followed by everyone.

  A false promise to repay a loan only works because people still trust promises. Make false promising universal, and lenders immediately stop believing promises—destroying the very institution the deceiver hoped to exploit. Lean verifies Kant's deduction while making the underlying institutional trust premises completely explicit.
formal_zh: 在包含信任依赖性与普遍欺骗摧毁信任两项显式制度公理的 `PromiseInstitution` 结构上，证明 `¬ PassesUniversalizability I .falsePromise`，并给出 `honest_promise_is_universalizable` 作为非空自洽验证。
formal_en: Within `PromiseInstitution`, proves `¬ PassesUniversalizability I .falsePromise` (Contradiction in Conception) alongside non-vacuity witness `honest_promise_is_universalizable`.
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
