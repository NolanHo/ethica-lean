/-
  Ethica.System.Epistemology
  =====================================
  Volume I of the Constructive System: Fallibilist & Safety-Based Epistemology.

  Responding to Gettier (A1), Fitch (A2), and Williamson (A3), this volume builds
  a positive epistemic framework for finite rational agents:
    - Knowledge is defined via Modal Safety (reliable across nearby worlds), not fragile JTB.
    - Closeness of worlds is reflexive & symmetric, NOT forced to be transitive,
      yielding a rigorous foundation for Epistemic Humility (Fallibilism).
    - Public truthful evidence updates strictly refine epistemic precision without losing truth.
-/

import Ethica.Core.Modal
import Ethica.Core.Audit

namespace Ethica.System

open Ethica.Core

/-
@entry
id: D1.1
kind: definition
volume: I
lean_name: Ethica.System.SafeKnowledge
depends: []
title_zh: 安全知识（模态安全条件）
title_en: Safe Knowledge (Modal Safety Condition)
statement_zh: 给定刻画“环境/感官相近性”的自反关系 `Close`，主体在现实世界 `w` 对命题 `p` 拥有“安全知识”，当且仅当：主体在 `w` 相信 `p`，且在所有与 `w` 相近的可能世界 `v` 中，凡主体相信 `p` 时，`p` 皆为真。
statement_en: Given a reflexive closeness relation `Close` over possible worlds, an agent has Safe Knowledge of `p` at world `w` iff the agent believes `p` at `w` and, in every world `v` close to `w`, whenever the agent believes `p`, `p` holds.
commentary_zh: |
  哲学史上的 Gettier 反例（见附录 A1）表明，“被证成的真信念（JTB）”无法抵御认知运气：
  一块停摆的钟在正午恰好指向十二点，主体虽偶然持有一个真信念，却并不构成知识。

  因此，本体系摒弃 JTB，而以“模态安全（Safety）”重构知识概念：
  真正的知识不仅在现实世界为真，更要求在所有与现实相近的可能世界中亦不致陷入错误。
commentary_en: |
  Gettier's counterexamples (Appendix A1) show that Justified True Belief is vulnerable to epistemic luck:
  a stopped clock happens to tell the right time twice a day, yet reading it does not yield knowledge.

  Our system replaces JTB with Modal Safety: genuine knowledge requires not merely getting things right
  in the actual world, but being reliable across all nearby worlds where the agent holds the same belief.
@end
-/

/-- A safety-epistemic space over worlds `W` with a reflexive closeness relation. -/
structure SafetyFrame (W : Type u) where
  Close : W → W → Prop
  close_refl : IsReflexive Close

/-- Modal Safety definition of Knowledge: believed at `w`, and never falsely believed in any close world. -/
def SafeKnowledge {W : Type u} (F : SafetyFrame W) (Bel : WorldProp W → WorldProp W)
    (p : WorldProp W) (w : W) : Prop :=
  Bel p w ∧ ∀ v, F.Close w v → Bel p v → p v

/-
@entry
id: E1.1
kind: theorem
volume: I
lean_name: Ethica.System.safe_knowledge_is_factive
depends: [D1.1]
title_zh: 安全知识必然为真（真理性定理）
title_en: Safe Knowledge Is Necessarily Factive
statement_zh: 凡构成安全知识的信念，在现实世界必然为真：`SafeKnowledge F Bel p w → p w`。
statement_en: Any belief qualifying as Safe Knowledge is necessarily true in the actual world.
commentary_zh: |
  即便我们在定义安全知识时没有显式把“p 在当前世界为真”单独列成独立条款，
  只要“现实世界与自身相近”（自反性），安全条件便自动推导出知识的真理性。
  换言之，可靠性天然包含真实性。
commentary_en: |
  Even without stipulating `p w` as a separate conjunct, reflexivity of closeness ensures that
  modal safety automatically entails factivity: genuine reliability entails truth.
@end
-/
theorem safe_knowledge_is_factive {W : Type u} (F : SafetyFrame W)
    (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (w : W) :
    SafeKnowledge F Bel p w → p w := by
  rintro ⟨hBel, hSafe⟩
  exact hSafe w (F.close_refl w) hBel

/-
@entry
id: E1.2
kind: theorem
volume: I
lean_name: Ethica.System.safe_knowledge_excludes_lucky_guess
depends: [D1.1]
title_zh: 安全知识排斥“认知运气”
title_en: Safe Knowledge Excludes Epistemic Luck
statement_zh: 如果在某个与现实相近的可能世界中，主体依然相信 `p` 但 `p` 为假（即该信念仅凭认知运气而在现实中为真），则该信念在现实世界中不构成安全知识。
statement_en: If there is a nearby world where the agent still believes `p` while `p` is false, the belief cannot be Safe Knowledge even if `p` happens to be true.
commentary_zh: |
  本定理从定义结构上排除了 Gettier 式的认知运气：
  在停摆之钟的情境中，只需时间微移便存在一个与现实相近的世界，主体依据同一视觉经验仍相信正午，而命题已为假。
  因此，仅靠偶然吻合获得的真信念被本体系严格归为非知识。
commentary_en: |
  This theorem formally seals the Gettier loophole: if a slight perturbation produces a false belief,
  the actual belief is disqualified as lucky coincidence rather than knowledge.
@end
-/
theorem safe_knowledge_excludes_lucky_guess {W : Type u} (F : SafetyFrame W)
    (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (w : W)
    (hNearError : ∃ v, F.Close w v ∧ Bel p v ∧ ¬ p v) :
    ¬ SafeKnowledge F Bel p w := by
  intro ⟨_, hSafe⟩
  obtain ⟨v, hClose, hBelv, hnpv⟩ := hNearError
  exact hnpv (hSafe v hClose hBelv)

/-
@entry
id: E1.3
kind: theorem
volume: I
lean_name: Ethica.System.fallibilist_humility
depends: [D1.1]
title_zh: 认知谦逊定理（有限主体的非绝对透明性）
title_en: Theorem of Epistemic Humility (Non-Luminosity of Finite Minds)
statement_zh: 在满足自反性与对称性（允许存在有限感官误差链）的安全框架中，主体拥有关于 `p` 的安全知识，并不普遍推出主体也拥有“我知道我知道 `p`”的二阶安全知识。
statement_en: On reflexive, symmetric safety frames with margin-of-error chains, having Safe Knowledge of `p` does not universally entail Safe Knowledge that one safely knows `p`.
commentary_zh: |
  传统笛卡尔主义假设心灵对自己完全透明（我只要知道，就必然确定无疑地知道自己知道）。
  本定理以有限构造模型证明：对具有有限分辨能力的真实理性主体而言，**知道一件事，不等于你对自己“是否安全地知道这件事”免疫误差**。
  这不是怀疑论的绝望，而是本体系倡导**开放批判与认知谦逊（Fallibilism）**的逻辑根基。
commentary_en: |
  Cartesian epistemology assumes a perfectly luminous mind (if I know, I infallibly know that I know).
  This constructive theorem demonstrates that finite agents with bounded discrimination can safely know `p`
  without safely knowing that they know `p`, grounding principled fallibilism and epistemic humility.
@end
-/

/-- 3-state perceptual chain with ±1 margin of error (reflexive & symmetric, non-transitive). -/
inductive MarginState where
  | s0 | s1 | s2
  deriving DecidableEq

def marginClose : MarginState → MarginState → Prop
  | .s0, .s0 | .s0, .s1 | .s1, .s0 | .s1, .s1 | .s1, .s2 | .s2, .s1 | .s2, .s2 => True
  | _, _ => False

def marginSafetyFrame : SafetyFrame MarginState where
  Close := marginClose
  close_refl := fun s => by cases s <;> trivial

/-- Agent confidently believes `p` (e.g., "not in state s2") across all states. -/
def alwaysBelieve : WorldProp MarginState → WorldProp MarginState :=
  fun _ _ => True

def notAtExtreme : WorldProp MarginState
  | .s0 => True
  | .s1 => True
  | .s2 => False

theorem fallibilist_humility :
    Countermodel
      (SafeKnowledge marginSafetyFrame alwaysBelieve notAtExtreme .s0)
      (SafeKnowledge marginSafetyFrame alwaysBelieve
        (SafeKnowledge marginSafetyFrame alwaysBelieve notAtExtreme) .s0) where
  premises_hold := by
    refine ⟨trivial, ?_⟩
    intro v hClose _
    cases v
    · trivial
    · trivial
    · exact False.elim hClose
  conclusion_fails := by
    intro ⟨_, hSafe2⟩
    have hAtS1 : SafeKnowledge marginSafetyFrame alwaysBelieve notAtExtreme .s1 :=
      hSafe2 .s1 trivial trivial
    exact hAtS1.2 .s2 trivial trivial

/-
@entry
id: E1.4
kind: theorem
volume: I
lean_name: Ethica.System.evidence_update_preserves_and_gains
depends: [D1.1]
title_zh: 真实证据更新的保真与增知定理
title_en: Truthful Evidence Update Preserves & Expands Knowledge
statement_zh: 当主体接收一条在现实世界为真的公共证据 `e`（将认知候选世界收缩到满足 `e` 的子集）时：（1）原有所有基于不可区分关系的知识全部得以保留；（2）主体必然获得关于证据 `e` 本身的新知识。
statement_en: Updating an agent's epistemic relation by truthful evidence `e` (restricting accessible worlds to those satisfying `e`) preserves all prior knowledge and strictly yields knowledge of `e`.
commentary_zh: |
  既然有限主体不是全知的，知识如何增长？
  借助动态认知逻辑（Public Announcement Logic）的收缩算子，我们证明：
  每一次真实且无损的证据更新，既不会让已有真知退化，又必然把新证据纳入知识边界。
  这为本体系的“渐进求真（Iterative Verification）”提供了动力机制。
commentary_en: |
  If finite agents are not omniscient, how does knowledge grow? Using a public-evidence restriction
  operator, we prove that truthful evidence updates never destroy prior knowledge while guaranteeing
  knowledge of the newly incorporated evidence.
@end
-/

/-- Restrict an epistemic accessibility relation `R` by truthful evidence `e`. -/
def UpdateRel {W : Type u} (R : W → W → Prop) (e : WorldProp W) : W → W → Prop :=
  fun w v => R w v ∧ e v

theorem evidence_update_preserves_and_gains {W : Type u}
    (R : W → W → Prop) (p e : WorldProp W) (w : W) :
    (Box R p w → Box (UpdateRel R e) p w) ∧
    Box (UpdateRel R e) e w := by
  constructor
  · intro hKp v ⟨hRv, _⟩
    exact hKp v hRv
  · intro v ⟨_, hev⟩
    exact hev

end Ethica.System
