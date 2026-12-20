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
title_zh: 停摆的钟：有理由且恰好说对，为什么还不算知道？
title_en: The Stopped Clock: Why a Justified True Belief Still Fails
thesis_zh: 两千年来人们以为“相信一件事、它碰巧为真、而且你有合理理由”就是知识——一块停摆的挂钟就足以把这套定义击穿。
thesis_en: For two millennia, knowledge was defined as Justified True Belief—yet a single stopped clock dismantles it.
prose_zh: |
  从柏拉图开始，哲学家们一直沿用一套直观公式：只要你相信一件事、这件事是真的、并且你有正当理由相信它，你就“知道”它。

  1963 年，哲学家盖梯尔（以及更早的罗素）举出了一个让整个哲学界拍案的例子：你看着客厅一向很准的挂钟指在十二点，便相信现在是正午。巧合的是，此刻确实是正午——只是挂钟昨天半夜就停摆了。

  三个条件你全都满足了，可你显然只是撞了大运。我们在计算机里用三个可能场景严格验证了这个反例：它直接促使我们在第一卷里放弃旧定义，改用“在相近处境里依然可靠”来重新定义知识。
prose_en: |
  Since Plato, philosophers treated knowledge as Justified True Belief. Then Bertrand Russell and Edmund Gettier offered a devastating puzzle: you check a normally reliable clock reading 12:00 at actual noon—unaware it stopped twelve hours ago.

  All three classical conditions hold, yet you merely got lucky. Lean verifies this 3-world countermodel directly, motivating our shift to Safe Knowledge in Volume I.
formal_zh: 构造 3-世界停摆之钟反模型 `clockFrame`，证明存在命题 `isNoon` 在 `luckyStop` 处满足 `JTB` 但不满足 `Knows`，从而证伪 `∀ p w, JTB p w → Knows p w`。
formal_en: Explicit 3-world countermodel `clockFrame` refuting `∀ p w, JTB p w → Knows p w` at `luckyStop`.
@end
-/
theorem jtb_does_not_imply_knowledge :
    ¬ (∀ p w, JTB (Believes clockFrame ()) clockJustified p w → Knows clockFrame () p w) := by
  intro hJTB
  exact gettier_countermodel.refutes (hJTB isNoon .luckyStop)

end Ethica.Epistemology
