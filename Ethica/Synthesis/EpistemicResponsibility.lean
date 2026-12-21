/-
  Ethica.Synthesis.EpistemicResponsibility
  =========================================
  Volume III: Cross-System Structural Laws Where Epistemology Meets Normative Ethics.

  Rather than hard-coding one ethical school, this volume is parameterized by ANY
  normative acceptability predicate `Acceptable : Act → W → Prop` (whether supplied
  by a consequentialist, constraint-based, or pluralist system from Volume II).

  Given any reflexive epistemic relation (Volume I), three neutral structural laws
  follow universally:
    3.1 Epistemic Risk Asymmetry under Uncertainty
    3.2 Structural Separation of Bounded Ignorance vs. Willful Avoidance of Inquiry
    3.3 Truth-Preserving Synergy of Honest Information Pooling
-/

import Ethica.Core.Modal
import Ethica.Epistemology.Dialectics
import Ethica.MetaEthics.Systems

namespace Ethica.Synthesis

open Ethica.Core

/--
  Neutral decision-epistemic model parameterized by:
  - `KRel`       : reflexive epistemic indistinguishability relation
  - `Acceptable` : whatever normative acceptability condition a chosen ethical system supplies
-/
structure NormativeDecision (W : Type u) (Act : Type v) where
  KRel       : W → W → Prop
  k_refl     : IsReflexive KRel
  Acceptable : Act → W → Prop

/-- An action is epistemically guaranteed acceptable across all states the agent cannot rule out. -/
def EpistemicallyGuaranteed {W : Type u} {Act : Type v}
    (D : NormativeDecision W Act) (a : Act) (w : W) : Prop :=
  Box D.KRel (D.Acceptable a) w

/-- An action carries a foreseeable normative breach in at least one epistemically possible state. -/
def ForeseeableBreach {W : Type u} {Act : Type v}
    (D : NormativeDecision W Act) (a : Act) (w : W) : Prop :=
  Dia D.KRel (mNot (D.Acceptable a)) w

/-- Restricting an agent's epistemic relation by truthful evidence `e`. -/
def UpdateByEvidence {W : Type u} (R : W → W → Prop) (e : WorldProp W) : W → W → Prop :=
  fun w v => R w v ∧ e v

/-- Pooling two agents' epistemic relations via intersection. -/
def PoolRelations {W : Type u} (R1 R2 : W → W → Prop) : W → W → Prop :=
  fun w v => R1 w v ∧ R2 w v

/-
@entry
id: 3.1
kind: theorem
volume: III
lean_name: Ethica.Synthesis.epistemic_risk_asymmetry
depends: [0.2, 0.4, 1.6, 2.7, 2.8, 2.9]
title_zh: 看不清后果时，安全方案与冒险方案为何并不平等？
title_en: When Outcomes Are Uncertain, Why Safe and Risky Choices Are Asymmetric
thesis_zh: 无论你采纳第二卷中的哪一类相容伦理系统，只要某个替代行动在你无法排除的所有状态下都符合该系统的规范要求，而另一个冒险行动在至少一种可能状态下会违背规范，两者在认知责任上便严格不对称。
thesis_en: Regardless of which consistent ethical family from Volume II supplies the acceptability standard, an action acceptable across all indistinguishable states is guaranteed acceptable in reality, while an action with a foreseeable breach loses epistemic justification.
prose_zh: |
  前两卷分别梳理了认知分支与相容的伦理系统家族。现在可以把两者接在一起，看一个与具体学派无关的通用问题：**当信息不全时，一个负责任的行动者面对“确定合规”与“可能违规”两个选项，逻辑结构上有什么区别？**

  这里的“规范可接受标准”保持完全开放——你可以代入后果主义的效用底线，也可以代入权利约束的尊严底线，或者多元论的帕累托标准。只要该标准一经给定，并且行动者的认知关系满足自反性（现实状态包含在自己无法排除的范围之内）：
  - 在所有可能状态下都符合标准的方案，在现实中必然符合标准；
  - 只要在某种无法排除的状态下会触犯规范，冒险方案就不再拥有“认知上确定合规”的辩护。

  不确定性并不会抹平两个选项的规范差距。
prose_en: |
  Putting Volumes I and II together yields a law that does not depend on picking one ethical camp. Plug in *any* acceptability criterion—whether consequentialist, rights-based, or pluralist. Whenever an agent's epistemic relation is reflexive, an option acceptable in every indistinguishable state is guaranteed acceptable in the actual state, whereas an option risking a breach in some indistinguishable state fails epistemic justification. Uncertainty never flattens the normative difference between the two.
formal_zh: 对任意自反规范决策模型 `D`（参数化于任意规范谓词 `Acceptable`），若 `EpistemicallyGuaranteed D safeAct w` 且 `ForeseeableBreach D riskyAct w`，则必有 `D.Acceptable safeAct w ∧ ¬ EpistemicallyGuaranteed D riskyAct w`。
formal_en: For any reflexive `NormativeDecision D`, `EpistemicallyGuaranteed D safeAct w` and `ForeseeableBreach D riskyAct w` entail `D.Acceptable safeAct w ∧ ¬ EpistemicallyGuaranteed D riskyAct w`.
@end
-/
theorem epistemic_risk_asymmetry {W : Type u} {Act : Type v}
    (D : NormativeDecision W Act) (safeAct riskyAct : Act) (w : W)
    (hSafe : EpistemicallyGuaranteed D safeAct w)
    (hRisk : ForeseeableBreach D riskyAct w) :
    D.Acceptable safeAct w ∧ ¬ EpistemicallyGuaranteed D riskyAct w := by
  constructor
  · exact hSafe w (D.k_refl w)
  · intro hRiskSafe
    obtain ⟨v, hK, hBreach⟩ := hRisk
    exact hBreach (hRiskSafe v hK)

/-
@entry
id: 3.2
kind: theorem
volume: III
lean_name: Ethica.Synthesis.willful_ignorance_separable_from_limitation
depends: [0.2, 3.1]
title_zh: “无力查明”与“故意不看”的界线
title_en: The Line Between Unavoidable Ignorance and Looking Away
thesis_zh: 同样在任意相容规范标准下，只要手边存在一条真实的、一旦核查就能明确揭示违规后果的证据，刻意回避核查就既会导致现实违规，也在原有认知范围内构成了可预见风险。
thesis_en: Under any chosen acceptability standard, if an available piece of truthful evidence would establish that an action breaches the norm, acting without checking both violates the norm in reality and already carried foreseeable risk beforehand.
prose_zh: |
  日常判断责任时，经常把两种截然不同的“不知道”混为一谈：一种是受限于客观条件确实无法查明，另一种是检验报告就放在手边，却为了维持“我不知情”的借口而故意不看。

  借助证据更新算子（把可能状态限制在满足真实证据的范围之内），我们可以不预设任何特定伦理学派、仅凭逻辑结构就将两者切分：如果那条真实证据一旦引入就会让行动者确知行动违规，那么即使行动者拒绝去查，该行动在现实中依然必然违规，且在查证之前就已经落入了行动者的可预见风险范围。
prose_en: |
  Everyday blame often blurs two very different kinds of ignorance: unavoidable limits of human inquiry versus refusing to open a lab report sitting on the desk.

  Using evidence restriction, logic cleanly separates them without presupposing a specific ethical school: if incorporating an available truthful piece of evidence would reveal a normative breach, then executing the action in willful ignorance both breaches the norm in reality and already carried foreseeable risk prior to inquiry.
formal_zh: 对任意 `NormativeDecision D` 与在现实状态 `w` 为真的证据 `e`，若引入证据 `e` 后即可确知行动 `a` 违规（`Box (UpdateByEvidence D.KRel e) (mNot (D.Acceptable a)) w`），则必有 `¬ D.Acceptable a w ∧ ForeseeableBreach D a w`。
formal_en: If `e w` holds and `Box (UpdateByEvidence D.KRel e) (mNot (D.Acceptable a)) w`, then `¬ D.Acceptable a w ∧ ForeseeableBreach D a w`.
@end
-/
theorem willful_ignorance_separable_from_limitation {W : Type u} {Act : Type v}
    (D : NormativeDecision W Act) (a : Act) (e : WorldProp W) (w : W)
    (he_true : e w)
    (hReveals : Box (UpdateByEvidence D.KRel e) (mNot (D.Acceptable a)) w) :
    ¬ D.Acceptable a w ∧ ForeseeableBreach D a w := by
  have hBreachAtW : ¬ D.Acceptable a w := hReveals w ⟨D.k_refl w, he_true⟩
  exact ⟨hBreachAtW, ⟨w, D.k_refl w, hBreachAtW⟩⟩

/-
@entry
id: 3.3
kind: theorem
volume: III
lean_name: Ethica.Synthesis.honest_information_pooling_synergy
depends: [0.2, 1.6]
title_zh: 两个视野有限的人，为什么值得诚实交换信息？
title_en: Why Two Bounded Observers Gain From Pooling Honest Information
thesis_zh: 当两个持有自反认知视野的主体诚实共享各自掌握的真实信息时，他们的联合视野既不会丢失真实状态，又会同时保留双方原本各自知道的全部事实。
thesis_en: When two agents with reflexive epistemic relations honestly pool their information, their joint epistemic state remains truth-tracking and preserves every fact known by either agent individually.
prose_zh: |
  无论两位讨论者最终选择第二卷里的哪一种价值体系，只要他们在事实层面希望做出更准确的判断，就会面对一个纯粹的认知问题：把各自有限的真实观察拼在一起，会不会因为彼此妥协而离真相更远？

  答案在结构上非常明确：只要双方的认知范围都包含现实状态（没有被虚假信息误导），将两者的候选状态取交集之后，现实状态依然稳稳留在交集里，同时甲方原本排除掉的错误假设和乙方原本排除掉的错误假设都会一起被保留下来。诚实的信息共享，对任何追求准确事实前提的规范系统都严格有益。
prose_en: |
  Regardless of which value system two people endorse, whenever they share a need for accurate factual premises, pooling truthful partial observations via intersection preserves the actual state and combines the knowledge of both participants without losing truth.
formal_zh: 若 `R1` 与 `R2` 均满足自反性，则其交集关系 `PoolRelations R1 R2` 仍满足自反性，且对任意命题 `p, q` 有 `Box R1 p w → Box (PoolRelations R1 R2) p w` 与 `Box R2 q w → Box (PoolRelations R1 R2) q w`。
formal_en: If `R1` and `R2` are reflexive, then `PoolRelations R1 R2` is reflexive and preserves all knowledge from both `R1` and `R2`.
@end
-/
theorem honest_information_pooling_synergy {W : Type u}
    (R1 R2 : W → W → Prop)
    (hRefl1 : IsReflexive R1) (hRefl2 : IsReflexive R2)
    (p q : WorldProp W) (w : W) :
    IsReflexive (PoolRelations R1 R2) ∧
    (Box R1 p w → Box (PoolRelations R1 R2) p w) ∧
    (Box R2 q w → Box (PoolRelations R1 R2) q w) := by
  refine ⟨fun x => ⟨hRefl1 x, hRefl2 x⟩, ?_, ?_⟩
  · intro h1 v ⟨hv1, _⟩
    exact h1 v hv1
  · intro h2 v ⟨_, hv2⟩
    exact h2 v hv2

end Ethica.Synthesis
