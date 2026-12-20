/-
  Ethica.System.EpistemicEthics
  ==============================
  Volume III of the Constructive System: Epistemic Ethics (The Synthesis).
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
title_zh: 看不清后果时，不能拿别人的安全去赌
title_en: When Uncertain, Do Not Gamble With Others' Dignity
thesis_zh: 如果一件事在你的认知范围内有酿成严重伤害的可能，而手边明明有公认安全的替代方案，你就不能以“反正还不确定”为由去冒险。
thesis_en: When a risky choice carries a foreseeable threat to human dignity and a known safe alternative exists, uncertainty is never a license to gamble.
prose_zh: |
  生活中最常听见的一句辩解是：“谁也说不准会不会出事，凭什么不让我试？”

  把第一卷的“有限认知”和第二卷的“尊严底线”拼在一起，答案立刻变得无比清晰。假设医生面前有两种药：一种经过充分验证、在所有可能体质下都不会危及生命；另一种还没测清，在某些完全可能出现的体质下会致命。

  这时，即便医生“不确定”眼前这位病人会不会过敏，两种方案在道德上也绝不平等——安全方案在现实中必然守住底线，而冒险方案已经跨进了“可预见伤害”的红区。**不确定性不是免死金牌，反而是应当谨慎的理由。**
prose_en: |
  A common excuse for recklessness is: "Nobody knows for sure that anything bad will happen!"

  Put Volume I's bounded knowledge together with Volume II's dignity boundary, and the flaw becomes clear. Imagine a doctor choosing between a thoroughly safe treatment and an untested drug that could be fatal under realistic conditions. Even without knowing for certain how this patient will react, the safe choice guarantees protection while the gamble introduces a foreseeable risk of grave harm. Uncertainty calls for precaution, not reckless betting.
formal_zh: 在自反认知决策模型 `D` 中，若 `EpistemicallySafe D safeAct w` 且 `ForeseeableRisk D riskyAct w`，则必然 `D.SafeOutcome safeAct w ∧ ¬ EpistemicallySafe D riskyAct w`。
formal_en: In any reflexive `EpistemicDecision`, `EpistemicallySafe D safeAct w` and `ForeseeableRisk D riskyAct w` imply `D.SafeOutcome safeAct w ∧ ¬ EpistemicallySafe D riskyAct w`.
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
title_zh: 故意不看，不能算“不知道”
title_en: Looking Away Does Not Count as Innocence
thesis_zh: 如果你只要花一点力气查看手边的真实证据，就能知道一件事会害人，却为了免责而故意闭上眼睛，那么“我当时不知道”不能替你开脱。
thesis_en: If an easily available piece of truthful evidence would have shown that your action causes harm, refusing to look does not shield you with the excuse "I didn't know."
prose_zh: |
  想象一家工厂怀疑废水可能超标有毒，检测报告已经放在办公桌上。厂长却故意不拆信封，直接下令排放。事后他辩解说：“我真不知道它有毒，所以我不是故意的。”

  这里必须把两种“不知道”彻底分开：
  - **无力得知**：你已经尽力核查，受限于人类的认知边界依然没法预见——这是有限理性的遗憾，值得谅解；
  - **故意无知**：真相就摆在眼前，你只是为了给自己留借口而拒绝查看。

  本定理表明，只要那份真实证据一旦查看就会揭示伤害，你的行动就既在事实上造成了伤害，也在你原本的认知边界内构成了可预见风险——装睡的人，躲不掉“应当去查明”的责任。
prose_en: |
  Suppose a factory manager suspects chemical runoff might be toxic, and the lab report is sitting unopened on the desk. The manager refuses to open it, orders the dump, and later protests: "I genuinely didn't know it was poisonous!"

  We must sharply separate two kinds of ignorance: excusable human limits after honest inquiry, and *willful ignorance*—deliberately staying in the dark to manufacture plausible deniability. Whenever an available truthful check would have revealed the harm, acting without checking both inflicts real harm and carries foreseeable risk.
formal_zh: 若真实证据 `e`（`e w`）一旦引入即可揭示行动 `a` 必然导致伤害（`Box (UpdateRel D.KRel e) (¬ SafeOutcome a) w`），则行动 `a` 必在现实世界造成伤害且原本即具可预见风险：`¬ D.SafeOutcome a w ∧ ForeseeableRisk D a w`。
formal_en: If truthful evidence `e w` would establish `Box (UpdateRel D.KRel e) (mNot (D.SafeOutcome a)) w`, then `¬ D.SafeOutcome a w ∧ ForeseeableRisk D a w`.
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
title_zh: 诚实对话，为什么总比一个人闷头想更接近真相？
title_en: Why Honest Dialogue Brings Us Closer to Truth
thesis_zh: 当两个诚实但视野有限的人互相分享各自掌握的真实线索时，他们不会因为交流而丢掉原有真理，反而一定会合出一幅更清晰的真相图景。
thesis_en: When two fallible but honest people pool what they genuinely see, neither loses truth—and together they form a strictly sharper picture of reality.
prose_zh: |
  在第一卷里我们承认：每个人的视野都有限，谁也不敢说自己绝不出错。那我们该怎么办？闭门造车，还是彼此交流？

  想象两个站在不同山坡上观察同一片森林的人：东坡的人看清了北边没有起火，西坡的人看清了南边没有起火。只要两人都诚实地说出自己所见，把两份真实观察拼在一起：
  1. 真实世界依然稳稳落在两人共同认可的范围内（不会因为交换意见就偏离真相）；
  2. 东坡的人原本知道的事、西坡的人原本知道的事，现在两个人都同时知道了。

  这不只是礼貌或美德，而是有限理性者逼近真理的**结构优势**——开放、诚实的理性对话，天生就比任何单一个体的独断更接近真相。
prose_en: |
  Volume I established that every individual perspective is limited. How should finite minds respond?

  Picture two observers watching a valley from opposite ridges: one can rule out smoke on the north side, the other on the south side. When they honestly pool their observations, reality still remains consistent with their joint view, and every fact known to either observer is preserved in their shared picture. Honest dialogue is not just polite—it is structurally superior to solitary certainty.
formal_zh: 设两个主体持有自反认知关系 `R_A` 与 `R_B`，其联合关系 `PooledRel R_A R_B w v := R_A w v ∧ R_B w v` 仍保持自反，且同时蕴含双方各自的全部原有知识。
formal_en: For reflexive epistemic relations `R_A` and `R_B`, `PooledRel R_A R_B` remains reflexive and preserves every proposition known under `R_A` or `R_B`.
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
