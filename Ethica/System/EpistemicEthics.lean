/-
  Ethica.System.EpistemicEthics
  ========================================
  Volume III of the Constructive System: Epistemic Ethics (The Synthesis).

  Bridges Volume I (Fallibilist Epistemology) and Volume II (Dignity Ethics) to answer:
  "How ought finite, uncertain agents act responsibly in a morally consequential world?"

  Core Positive Theorems:
    - EM3.1 Precautionary Obligation Under Uncertainty (avoiding foreseeable dignity catastrophe)
    - EM3.2 Willful Ignorance Is No Excuse (formal separation of boundedness vs. avoidance)
    - EM3.3 Rational Dialogue & Epistemic Synergy (honest evidence sharing strictly improves precision)
-/

import Ethica.Core.Modal
import Ethica.System.Epistemology
import Ethica.System.Ethics

namespace Ethica.System

open Ethica.Core

/--
  A decision-epistemic situation for a finite moral agent:
  - `W`   : possible worlds
  - `Act` : available actions
  - `KRel`: worlds epistemically indistinguishable to the agent at current world `w`
  - `SafeOutcome act v`: taking `act` in world `v` preserves everyone's dignity floor
-/
structure EpistemicDecision (W : Type u) (Act : Type v) where
  KRel        : W → W → Prop
  k_refl      : IsReflexive KRel
  SafeOutcome : Act → W → Prop

/-- An action is epistemically guaranteed safe at `w` iff it is safe in every world the agent considers possible. -/
def EpistemicallySafe {W : Type u} {Act : Type v}
    (D : EpistemicDecision W Act) (a : Act) (w : W) : Prop :=
  Box D.KRel (D.SafeOutcome a) w

/-- An action poses a foreseeable dignity risk at `w` iff some epistemically possible world suffers a dignity breach. -/
def ForeseeableRisk {W : Type u} {Act : Type v}
    (D : EpistemicDecision W Act) (a : Act) (w : W) : Prop :=
  Dia D.KRel (mNot (D.SafeOutcome a)) w

/-
@entry
id: EM3.1
kind: theorem
volume: III
lean_name: Ethica.System.precautionary_duty_under_uncertainty
depends: [E1.1, M2.2]
title_zh: 不确定性下的谨慎原则（尊严预防定理）
title_en: Precautionary Duty Under Epistemic Uncertainty
statement_zh: 在认知不确定环境下，若行动 `safeAct` 在主体所有认知可能的世界中均能保住尊严底线，则（1）`safeAct` 在真实世界必然保证安全；（2）任何存在“可预见尊严风险”的冒险行动 `riskyAct` 都严格不具备认知安全保障（不可与 `safeAct` 等同辩护）。
statement_en: Under epistemic uncertainty, if an action `safeAct` preserves dignity across all epistemically possible worlds, it is guaranteed safe in the actual world, whereas any action with foreseeable dignity risk fails epistemic safety.
commentary_zh: |
  当第一卷的有限认知模型与第二卷的尊严底线约束相结合，便自然导出一项适用于医学、公共治理与人工智能安全的谨慎原则：
  在存在可预见的不可逆尊严伤害风险，且同时存在认知上已知安全的替代方案时，不确定性本身不足以构成冒险行动的规范辩护。
commentary_en: |
  Where fallibilist epistemology meets dignity ethics, a crisp precautionary theorem emerges:
  when an agent has an epistemically safe alternative, foreseeable risk of dignity violation
  cannot be justified merely by appealing to uncertainty.
@end
-/
theorem precautionary_duty_under_uncertainty {W : Type u} {Act : Type v}
    (D : EpistemicDecision W Act) (safeAct riskyAct : Act) (w : W)
    (hSafe : EpistemicallySafe D safeAct w)
    (hRisk : ForeseeableRisk D riskyAct w) :
    D.SafeOutcome safeAct w ∧ ¬ EpistemicallySafe D riskyAct w := by
  constructor
  · exact hSafe w (D.k_refl w)
  · intro hRiskSafe
    obtain ⟨v, hK, hUnsafe⟩ := hRisk
    exact hUnsafe (hRiskSafe v hK)

/-
@entry
id: EM3.2
kind: theorem
volume: III
lean_name: Ethica.System.willful_ignorance_no_excuse
depends: [E1.4, EM3.1]
title_zh: 故意无知不可免责定理
title_en: Willful Ignorance Provides No Moral Excuse
statement_zh: 设主体在当前世界 `w` 对行动 `a` 是否会造成伤害尚不确定（存在可预见风险），但存在一条真实的、可低成本获取的公共证据 `e`，一旦查证该证据，主体本可以明确知晓行动 `a` 必然导致尊严伤害（`Box (UpdateRel KRel e) (¬ SafeOutcome a) w`）。则主体在真实世界执行 `a` 必然造成实际伤害，其“我当时不知道”不能构成认知正当性。
statement_en: If an agent faces foreseeable risk yet has access to truthful inquiry `e` that would reveal `a` causes a dignity violation, then executing `a` in willful ignorance necessarily causes actual harm and violates the Duty to Inquire.
commentary_zh: |
  本定理在形式层面清晰区分了两种性质截然不同的“无知”：
  - **不可避免的认知局限**：即便穷尽合理可得的证据仍无法预见风险，属于有限理性之边界；
  - **故意无知（Willful Ignorance）**：本可通过查证可得证据 `e` 识别伤害，却刻意回避信息以维持形式上的“不知情”，则仍违背知情义务（Duty to Inquire），不具备规范上的免责效力。
commentary_en: |
  This theorem draws a sharp formal boundary between excusable bounded rationality and culpable
  willful ignorance: refusing an available truthful inquiry that would reveal harm does not
  shield the agent from moral responsibility.
@end
-/
theorem willful_ignorance_no_excuse {W : Type u} {Act : Type v}
    (D : EpistemicDecision W Act) (a : Act) (e : WorldProp W) (w : W)
    (he_true : e w)
    (hInquiryRevealsHarm : Box (UpdateRel D.KRel e) (mNot (D.SafeOutcome a)) w) :
    ¬ D.SafeOutcome a w ∧ ForeseeableRisk D a w := by
  have hHarmAtW : ¬ D.SafeOutcome a w :=
    hInquiryRevealsHarm w ⟨D.k_refl w, he_true⟩
  exact ⟨hHarmAtW, ⟨w, D.k_refl w, hHarmAtW⟩⟩

/-
@entry
id: EM3.3
kind: theorem
volume: III
lean_name: Ethica.System.rational_dialogue_epistemic_synergy
depends: [E1.3, E1.4]
title_zh: 理性对话的认知协同定理
title_en: Epistemic Synergy of Honest Rational Dialogue
statement_zh: 设两个有限理性主体 `A` 与 `B` 各自持有自反的认知关系 `R_A` 与 `R_B`（均不排斥真实世界）。当二者诚实共享证据形成联合认知关系 `R_joint w v := R_A w v ∧ R_B w v` 时：（1）联合认知依然保持自反与真理性；（2）联合认知严格不劣于任何一方单独的认知，即 `A` 原有知识与 `B` 原有知识全部自动汇总进共同知识库。
statement_en: When two finite agents with reflexive epistemic relations `R_A` and `R_B` honestly pool their information (`R_A ∩ R_B`), the pooled epistemic state remains reflexive (truth-tracking) and preserves every piece of knowledge held by either agent.
commentary_zh: |
  由第一卷确立的认知谦逊出发，本定理为公共理性与开放商谈（如密尔与哈贝马斯传统）提供了严格的认知奠基：
  两个持有真实局部视角的有限主体诚实共享证据时，其联合认知状态既不丧失真理性，又严格保全并整合了双方的既有知识。
commentary_en: |
  Combining individual fallibilism with truthful information pooling provides a formal epistemic
  foundation for open rational dialogue: pooling independent truthful perspectives never forfeits
  truth and strictly preserves (and often expands) the knowledge of both participants.
@end
-/
def PooledRel {W : Type u} (R_A R_B : W → W → Prop) : W → W → Prop :=
  fun w v => R_A w v ∧ R_B w v

theorem rational_dialogue_epistemic_synergy {W : Type u}
    (R_A R_B : W → W → Prop)
    (hReflA : IsReflexive R_A) (hReflB : IsReflexive R_B)
    (p q : WorldProp W) (w : W) :
    IsReflexive (PooledRel R_A R_B) ∧
    (Box R_A p w → Box (PooledRel R_A R_B) p w) ∧
    (Box R_B q w → Box (PooledRel R_A R_B) q w) := by
  refine ⟨fun x => ⟨hReflA x, hReflB x⟩, ?_, ?_⟩
  · intro hAp v ⟨hAv, _⟩
    exact hAp v hAv
  · intro hBq v ⟨_, hBv⟩
    exact hBq v hBv

end Ethica.System
