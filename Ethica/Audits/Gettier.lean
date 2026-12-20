/-
  Ethica.Epistemology.Gettier
  ======================================
  [VERDICT: REFUTED]
  Refutation of Plato's Classical JTB (Justified True Belief) definition of Knowledge
  via Edmund Gettier's (1963) / Bertrand Russell's Stopped-Clock countermodel.
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Epistemology.Basic

namespace Ethica.Epistemology

open Ethica.Core

/-- Classical tripartite definition of Knowledge: Justified True Belief (JTB). -/
def JTB {W : Type u} (Believes Justified : WorldProp W → WorldProp W)
    (p : WorldProp W) (w : W) : Prop :=
  p w ∧ Believes p w ∧ Justified p w

/--
  Russell / Gettier "Stopped Clock" scenario:
  - `luckyStop`   : It really is 12:00, and the clock reads 12:00, ONLY because it stopped 12h ago.
  - `unluckyStop` : It is actually 03:00, yet the stopped clock still reads 12:00 (indistinguishable!).
  - `workingClock`: It is 12:00 and the clock is functioning normally (what the agent believes).
-/
inductive ClockWorld where
  | luckyStop
  | unluckyStop
  | workingClock
  deriving DecidableEq

/-- The proposition "It is currently 12:00". -/
def isNoon : WorldProp ClockWorld
  | .luckyStop    => True
  | .unluckyStop  => False
  | .workingClock => True

/-- The agent's epistemic indistinguishability: seeing a clock read 12:00 cannot distinguish any of the 3 worlds. -/
def clockKRel : Unit → ClockWorld → ClockWorld → Prop
  | (), _, _ => True

/-- The agent's belief worlds: assuming the normally reliable clock works properly. -/
def clockBRel : Unit → ClockWorld → ClockWorld → Prop
  | (), _, v => v = .workingClock

def clockFrame : EpistemicFrame ClockWorld Unit where
  KRel := clockKRel
  BRel := clockBRel

/-- Justification based on normal perceptual reliability of a clock that appears to read 12:00. -/
def clockJustified (p : WorldProp ClockWorld) (w : ClockWorld) : Prop :=
  Believes clockFrame () p w ∧ (w = .luckyStop ∨ w = .unluckyStop ∨ w = .workingClock)

/--
  Constructive Gettier Countermodel:
  At `luckyStop`, the agent has a Justified True Belief that `isNoon`,
  yet does NOT possess knowledge (`¬ Knows clockFrame () isNoon .luckyStop`).
-/
theorem gettier_countermodel :
    Countermodel
      (JTB (Believes clockFrame ()) clockJustified isNoon .luckyStop)
      (Knows clockFrame () isNoon .luckyStop) where
  premises_hold := by
    refine ⟨trivial, ?_, ?_⟩
    · intro v hv
      subst hv
      exact trivial
    · refine ⟨?_, Or.inl rfl⟩
      intro v hv
      subst hv
      exact trivial
  conclusion_fails := by
    intro hKnows
    exact hKnows .unluckyStop trivial

/--
  [REFUTATION THEOREM]
  Plato's JTB thesis (`∀ p w, JTB p w → Knows p w`) is formally false in this model.
-/
/-
@entry
id: A1
kind: refutation
volume: A
lean_name: Ethica.Epistemology.jtb_does_not_imply_knowledge
depends: []
title_zh: Gettier 反例：证成真信念（JTB）不等于知识
title_en: Gettier Countermodel: Justified True Belief ≠ Knowledge
statement_zh: 构造罗素/Gettier“停摆之钟” 3-世界反模型，严格证伪柏拉图经典命题“凡被证成的真信念即为知识”。
statement_en: A 3-world Stopped-Clock countermodel formally refutes Plato's classical thesis that Justified True Belief suffices for Knowledge.
commentary_zh: |
  在 `luckyStop` 世界里，现实时间恰好是 12:00，停摆的钟也恰好指着 12:00。
  主体同时满足“为真”“相信”“有合理依据”，但在视觉完全不可区分的 `unluckyStop`（实际是 3:00）里命题为假。
  这一反例直接催生了本体系第一卷的“安全知识（D1.1）”。
commentary_en: |
  In `luckyStop`, it really is noon and the stopped clock reads noon—yielding True, Believed, and Justified—yet
  it is indistinguishable from `unluckyStop` where it is 3:00. This refutation motivates Safe Knowledge (D1.1) in Volume I.
@end
-/
theorem jtb_does_not_imply_knowledge :
    ¬ (∀ p w, JTB (Believes clockFrame ()) clockJustified p w → Knows clockFrame () p w) := by
  intro hJTB
  exact gettier_countermodel.refutes (hJTB isNoon .luckyStop)

end Ethica.Epistemology
