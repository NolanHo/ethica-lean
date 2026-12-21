/-
  Ethica.Epistemology.Dialectics
  ===============================
  Volume I: How Do We Come to Know?
  A continuous story of stepwise relaxation of ideal assumptions, plus four substantive
  epistemic theorems:

  Part A — From Naive Belief to the Turn to Modal Logic:
    1.1 Does Believing Mean Knowing? (pure subjective belief)
    1.2 What If You Believe and Happen to Be Right? (lucky true belief)
    1.3 A Two-Thousand-Year Definition, a Stopped Clock, and the Turn to Modal Logic (JTB -> Modal)
    1.4 Pushing Modal Knowledge to the Extreme (Fitch collapse & margin-of-error chain)

  Part B — Stepwise Relaxation (Nested Epistemic Models) & Substantive Theorems:
    1.5 Layer 1 (Ideal S5) & Theorem: "Everyone Knows" ≠ Common Knowledge
    1.6 Relaxing Transitivity: S5 as a Special Case of Fallibilist Safety
    1.7 Relaxing Binary Cutoffs: Certain Knowledge as Credence = 1
    1.8 Theorem (Cromwell's Rule): Zero-Prior Dogmatism Cannot Be Corrected by Evidence
    1.9 Theorem (Order Invariance): Rational Evidence Updating Is Independent of Arrival Order
    1.10 Theorem (Confirmation Boost): Verified Risky Predictions Strictly Raise Credence
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Epistemology.Basic
import Ethica.Audits.Gettier
import Ethica.Audits.FitchParadox
import Ethica.Audits.MooreAndKK

namespace Ethica.Epistemology

open Ethica.Core

/-! ### Part A: From Naive Belief to the Turn to Modal Logic -/

/-
@entry
id: 1.1
kind: refutation
volume: I
lean_name: Ethica.Epistemology.pure_belief_allows_contradiction
depends: [0.1]
title_zh: 相信一件事，等于知道它吗？
title_en: Does Believing Something Mean Knowing It?
thesis_zh: 如果仅仅把知识等同于“某人相信一件事”，两个彼此矛盾的判断就会同时获得知识的资格，认知便失去了区分真假的能力。
thesis_en: If knowledge meant nothing more than holding a belief, two directly contradictory claims could both count as knowledge, stripping cognition of any tie to truth.
prose_zh: |
  要追问“什么才算知道”，最朴素的念头就是从自己的确信开始：我心里笃定某件事，算不算知道它？

  顺着这个念头往下想一步。同一时刻，甲笃信“窗外正在下雨”，乙笃信“窗外没有下雨”。如果主观相信本身就足以构成知识，那么“正在下雨”和“没有下雨”就必须同时被承认为知识。

  但现实世界在同一地点、同一时刻只能处于其中一种状态。把主观确信直接当成知识，会立刻让互相矛盾的判断享有同等地位。因此，要谈论知识，至少得加上第一项约束：所相信的内容必须与现实相符。
prose_en: |
  The simplest possible starting point for epistemology is pure belief: "if someone firmly believes a statement, they know it."

  Follow that assumption one step forward. Suppose person A believes it is raining outside while person B believes it is not. If belief alone constituted knowledge, two incompatible statements would simultaneously qualify as knowledge. Since the world cannot both be raining and not raining in the same state, knowledge must at minimum track truth.
formal_zh: 构造双主体模型证明：存在现实状态 `w` 与命题 `p`，使得主体 A 相信 `p` 且主体 B 相信 `¬p` 同时成立，从而“凡相信皆为真知”导出矛盾。
formal_en: Exhibits a two-agent model where agent A believes `p` and agent B believes `¬p` at the same state `w`, refuting the thesis that belief alone guarantees truth.
@end
-/
theorem pure_belief_allows_contradiction :
    ∃ (W : Type) (BelA BelB : WorldProp W → WorldProp W) (p : WorldProp W) (w : W),
      BelA p w ∧ BelB (mNot p) w ∧ ¬ (p w ∧ mNot p w) := by
  refine ⟨Bool, fun _ _ => True, fun _ _ => True, fun b => b = true, true, trivial, trivial, ?_⟩
  rintro ⟨hp, hnp⟩
  exact hnp hp

/-
@entry
id: 1.2
kind: refutation
volume: I
lean_name: Ethica.Epistemology.true_belief_vulnerable_to_luck
depends: [0.1, 1.1]
title_zh: 相信，而且碰巧说对了呢？
title_en: What If You Believe It—and Happen to Be Right?
thesis_zh: 加上“必须为真”之后，依然无法把真正的认识和闭眼盲猜区分开来——只要换一个完全可能出现的相反结果，同一套猜法立刻出错。
thesis_en: Requiring belief to be true still fails to separate genuine understanding from a blind guess that happened to land on the right side.
prose_zh: |
  既然单靠相信不够，最自然的下一个想法，是把知识理解成“为真的信念”：我既相信它，它又确实是真的。

  但放进日常情境里一试就会发现不对劲。有人在硬币落地前闭着眼睛猜“正面”，揭开手一看，果然是正面。他相信正面，现实也确实是正面。如果这就算知识，那么只要硬币翻向反面（在完全相同的条件下这同样可能发生），他凭着一模一样的猜法就会出错。

  单靠“相信且为真”，分不清“知道”与“蒙对”。于是人类很自然地又往前走了一步：要求信念背后不仅为真，还必须有**合理的依据或证成**。这就诞生了哲学史上延续了两千年的经典答案——被证成的真信念（JTB）。
prose_en: |
  After bare belief falls short, the next natural candidate is true belief: you believe a claim, and it turns out to be true.

  Yet imagine guessing "heads" before a fair coin is uncovered, and getting lucky. Under the exact same conditions, the coin could just as easily have landed tails, leaving your belief false. Mere true belief cannot separate knowledge from luck, leading to Plato's classical definition: Justified True Belief (JTB).
formal_zh: 在双状态硬币模型 `Bool` 上构造反模型：主体的盲猜信念在 `true` 状态下为真（满足真信念），但在无认知区分的状态 `false` 下依然保持同一信念却为假。
formal_en: Two-state coin countermodel showing that an agent holding a blind true belief at `true` holds the same belief falsely at the indistinguishable state `false`.
@end
-/
theorem true_belief_vulnerable_to_luck :
    ∃ (W : Type) (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (wGood wBad : W),
      (p wGood ∧ Bel p wGood) ∧ (¬ p wBad ∧ Bel p wBad) :=
  ⟨Bool, fun _ _ => True, fun b => b = true, true, false,
    ⟨rfl, trivial⟩, ⟨Bool.noConfusion, trivial⟩⟩

/-
@entry
id: 1.3
kind: refutation
volume: I
lean_name: Ethica.Epistemology.jtb_eliminated_by_gettier
depends: [0.1, 1.2]
title_zh: 延续两千年的定义，与一块停摆的钟（为什么需要模态逻辑？）
title_en: A Two-Thousand-Year Definition, a Stopped Clock, and the Turn to Modal Logic
thesis_zh: 柏拉图提出“有理由的真信念（JTB）”沿用了两千年，却在一块停摆的挂钟面前失效；也正是为了把“恰好撞对”和“真正可靠”区分开，哲学才不得不引入“其它可能情况”——也就是模态逻辑。
thesis_en: Plato's "Justified True Belief" stood for two millennia until a stopped clock broke it—and trying to separate coincidence from reliability is precisely why epistemology had to bring in alternative possibilities, i.e., modal logic.
prose_zh: |
  从柏拉图的《泰阿泰德篇》开始，西方哲学整整两千年都大体沿用着这套直观公式：只要你相信一件事、这件事为真、而且你有合理理由相信它（简称 JTB），你就“知道”它。

  直到二十世纪，罗素和盖梯尔举出了“停摆的钟”这个例子，才让整个领域突然意识到问题出在哪里：你抬头看客厅里一向走得很准的挂钟，指针指在十二点，于是相信现在是中午十二点。凑巧的是，眼下确实是十二点——只不过这块钟昨天半夜就已经停摆了。

  三个条件你全都满足了：你相信它是十二点，现实确实是十二点，而且看客厅里一向精准的挂钟完全是合情合理的理由。可直觉清楚地告诉我们，你并不算“知道”现在几点，只是刚好在停摆的指针重合的那一刻抬了头。

  **这里藏着现代认知哲学最关键的一次转折：为什么单看眼前这一个静止的现实场景，永远修不好 JTB？**

  因为在这个静止的现实瞬间里，看停摆的钟和看正常的钟，表面上的“相信”“为真”“有理由”全是一模一样的。两者真正的差别，藏在**没发生、但差一点就发生的其他情况**里——如果早一分钟或晚一分钟抬头，正常挂钟依然会让你答对，停摆挂钟却立刻会让你出错。

  一旦我们必须同时考察“现实状态”和“与现实相近的其它可能状态”，传统的静态逻辑就不够用了——这正是哲学引入**可能世界与模态逻辑**（第零卷所介绍的工具）的真正来由：不是为了把简单问题搞复杂，而是只有把视野放进“所有可能出现的相关状态”里，才能真正把可靠认识和巧合分开。
prose_en: |
  From Plato's *Theaetetus* onward, Justified True Belief stood for two millennia until Russell and Gettier's stopped clock broke it: you look at a normally accurate wall clock reading 12:00 at actual noon, unaware it stopped twelve hours earlier.

  All three static conditions—belief, truth, and ordinary justification—hold in that instant, yet you merely got lucky. Looking only at the single actual snapshot cannot distinguish a working clock from a stopped one; the difference lies in *what would have happened* had you glanced a minute earlier or later. That is why epistemology had to turn to possible states and modal logic.
formal_zh: 直接调用停摆之钟三状态反模型，证伪经典 JTB 命题 `∀ p w, JTB p w → Knows p w`。
formal_en: Refutes `∀ p w, JTB p w → Knows p w` via the 3-state stopped-clock countermodel (`jtb_does_not_imply_knowledge`).
@end
-/
theorem jtb_eliminated_by_gettier :
    ¬ (∀ p w, JTB (Believes clockFrame ()) clockJustified p w → Knows clockFrame () p w) :=
  jtb_does_not_imply_knowledge

/-
@entry
id: 1.4
kind: tension
volume: I
lean_name: Ethica.Epistemology.ideal_omniscience_and_luminosity_excluded
depends: [0.3, 0.4, 1.3]
title_zh: 把模态要求推向极致：全知与透明心灵的困境
title_en: Pushing Modal Knowledge to the Extreme: Omniscience and Luminosity
thesis_zh: 引入模态逻辑之后，如果顺手把要求推到最理想的状态——既认为“一切真理原则上皆可知”，又要求“只要知道就一定知道自己知道”——就会遇到两个意想不到的困境。
thesis_en: Once modal logic enters the picture, pushing knowledge to an idealized extreme—claiming every truth is knowable and every piece of knowledge is transparent to itself—runs into two sharp difficulties.
prose_zh: |
  既然把视野打开到了“其它可能状态”，逻辑学家很自然地尝试给知识写下最干净、最强有力的规则，但两个问题很快浮了出来：

  第一个问题叫**菲奇可知性悖论**：如果相信“任何真理原则上都可以被知道”，那么在经典逻辑里，假设存在哪怕一条“尚未被知道的真理”，把可知性套用到“它是真的且没人知道它”这句话本身，就会立刻自相矛盾——因为一旦有人知道了它，就同时知道了“它是真的”和“没人知道它”。结果，这条看似温和的乐观主张，竟然被迫坍缩成荒谬的“一切真理现在都已经被知道了”。

  第二个问题来自**感官误差**（威廉姆森的估树高例子）：只要人的分辨能力存在哪怕一英寸的微小误差，三个相邻状态就会打破传递性（见 0.3 节）。当树高 100 英寸时，你可以确实知道“它不到 102 英寸”，却无法确定地知道“自己知道它不到 102 英寸”。

  这两个困境给了我们一条清晰的路线图：接下来，我们可以从**理想化假设最多**的模型开始，一步一步放松不切实际的假设，看看每放宽一层，我们的认知工具会如何贴近真实世界，又能推出哪些真正有用的规律。
prose_en: |
  Pushing modal knowledge to its strongest idealizations hits two walls: Fitch's Paradox (where "every truth is knowable" classically collapses into "every truth is already known") and Williamson's margin-of-error chain (where tiny perceptual errors break transitivity and defeat unconditional self-knowledge).

  Rather than treating these as dead ends, we can build a progressive story: start with the cleanest idealized model, then relax one ideal assumption at a time—watching each layer strictly contain the previous one as a special case.
formal_zh: 联合证出两项结论：（1）任意 `FitchSystem` 中可知性原则必导出全知；（2）在自反、对称但非传递的 ±1 误差链 `marginRel` 上，KK 原理 `K p → K K p` 失效。
formal_en: Jointly certifies (1) Fitch's collapse of knowability into omniscience on any `FitchSystem`, and (2) failure of unconditional KK on `marginRel`.
@end
-/
theorem ideal_omniscience_and_luminosity_excluded :
    (∀ {W : Type} (S : FitchSystem W),
      (∀ p w, p w → S.Poss (S.K p) w) → ∀ p w, p w → S.K p w) ∧
    ¬ (∀ p w, Box marginRel p w → Box marginRel (Box marginRel p) w) :=
  ⟨fun S h => fitch_omniscience_collapse S h, kk_fails_without_transitivity⟩

/-! ### Part B: Stepwise Relaxation (S5 ⊂ Fallibilist Safety ⊂ Graded Credence) & Core Theorems -/

/-- Three-state Emperor's New Clothes model showing EveryoneKnows ≠ CommonKnowledge inside S5. -/
inductive EmperorWorld where
  | w0  -- Actual state: emperor has no clothes
  | w1  -- Alternative state: emperor still has no clothes
  | w2  -- Alternative state: emperor wears clothes
  deriving DecidableEq

inductive Observer where
  | alice
  | bob
  deriving DecidableEq

/-- Alice partitions states into `{w0, w1}` and `{w2}`; Bob partitions into `{w0}` and `{w1, w2}`. -/
def emperorKRel : Observer → EmperorWorld → EmperorWorld → Prop
  | .alice, .w0, .w0 | .alice, .w0, .w1 | .alice, .w1, .w0 | .alice, .w1, .w1 | .alice, .w2, .w2 => True
  | .bob,   .w0, .w0 | .bob,   .w1, .w1 | .bob,   .w1, .w2 | .bob,   .w2, .w1 | .bob,   .w2, .w2 => True
  | _, _, _ => False

def emperorS5 : S5Epistemic EmperorWorld Observer where
  KRel := emperorKRel
  BRel := emperorKRel
  k_refl := fun a w => by cases a <;> cases w <;> trivial
  k_trans := fun a w v u hwv hvu => by cases a <;> cases w <;> cases v <;> cases u <;> simp_all [emperorKRel]
  k_symm := fun a w v h => by cases a <;> cases w <;> cases v <;> exact h

def emperorNaked : WorldProp EmperorWorld
  | .w0 => True
  | .w1 => True
  | .w2 => False

/-
@entry
id: 1.5
kind: theorem
volume: I
lean_name: Ethica.Epistemology.everyone_knows_not_common_knowledge
depends: [0.2, 0.3, 0.4, 1.4]
title_zh: 第一层（最理想模型 S5）与推论：“人人都知道”不等于“公共知识”
title_en: Layer 1 (Ideal S5) & Theorem: "Everyone Knows" Does Not Equal Common Knowledge
thesis_zh: 即使在没有感官误差的最理想世界（S5）里，现场的每一个人都分别知道了真相，也绝不等于这件事已经成为“公共知识”——这正是“皇帝的新衣”中集体沉默的逻辑根源。
thesis_en: Even inside the cleanest error-free epistemic model (S5), the fact that every individual knows a truth does not make it Common Knowledge—explaining why shared secrets still fail to trigger collective action.
prose_zh: |
  我们先从理想化程度最高的一层出发：假设没有感官模糊，每个主体把可能状态切成一个个清晰的格子（等价关系，即 S5 系统）。这在纯数学推理、离散信息博弈与通信协议里完全成立。

  即使在这一最干净的模型里，多主体互动就已经冒出了一条极具现实分量的推论：**“每个人都知道”与“公共知识”之间隔着一道鸿沟。**

  想象安徒生《皇帝的新衣》里的广场：甲亲眼看见皇帝没穿衣服，乙也亲眼看见皇帝没穿衣服——现场的**每个人都知道真相**。可只要没有人当众喊出来，甲就无法排除“也许乙眼里看到的皇帝是穿着衣服的”这种可能；于是甲不知道“乙知道真相”，公共知识并未形成，大家各自保持沉默。直到小孩当众喊出一句，把“人人皆知”变成“大家都知道彼此都知道”，整个局势才会瞬间反转。

  我们在严格满足 S5 全部公理的三状态双人模型里，证明了“人人皆知”确实推不出“公共知识”。
prose_en: |
  We begin at the most idealized layer: error-free S5 partitions. Even here, multi-agent reasoning reveals a striking social law: **Everyone Knows** is strictly weaker than **Common Knowledge**.

  In the *Emperor's New Clothes*, Alice knows the emperor is naked and Bob knows the emperor is naked—so everyone knows. Yet Alice cannot rule out a state where Bob still thinks the emperor is clothed. Until a public announcement bridges the gap to Common Knowledge ("everyone knows that everyone knows..."), collective action stays frozen. We prove this gap inside a concrete 3-state S5 model.
formal_zh: 在满足全部 S5 公理的双主体三状态模型 `emperorS5` 中，证明在状态 `w0` 下 `EveryoneKnows emperorNaked` 成立，而 `CommonKnowledge emperorNaked` 不成立（甚至 `¬ Knows alice (Knows bob emperorNaked) w0`）。
formal_en: Inside the verified S5 model `emperorS5`, proves `EveryoneKnows emperorNaked .w0` holds while `¬ CommonKnowledge emperorNaked .w0`.
@end
-/
theorem everyone_knows_not_common_knowledge :
    EveryoneKnows emperorS5.toEpistemicFrame emperorNaked .w0 ∧
    ¬ CommonKnowledge emperorS5.toEpistemicFrame emperorNaked .w0 := by
  constructor
  · intro a v hR
    cases a <;> cases v <;> simp_all [emperorS5, emperorKRel, emperorNaked]
  · intro hCK
    have hReach : GroupReach emperorS5.toEpistemicFrame .w0 .w2 :=
      GroupReach.trans (v := .w1)
        (GroupReach.step (a := .alice) (by simp [emperorS5, emperorKRel]))
        (GroupReach.step (a := .bob)   (by simp [emperorS5, emperorKRel]))
    exact hCK .w2 hReach

/-! ### Layer 2: Relaxing Transitivity (S5 ⊂ Fallibilist Safety) -/

/-- A safety-epistemic space over states `W` with a reflexive closeness relation. -/
structure SafetyFrame (W : Type u) where
  Close : W → W → Prop
  close_refl : IsReflexive Close

/-- Modal Safety definition of Knowledge: believed at `w`, and never falsely believed in any close state. -/
def SafeKnowledge {W : Type u} (F : SafetyFrame W) (Bel : WorldProp W → WorldProp W)
    (p : WorldProp W) (w : W) : Prop :=
  Bel p w ∧ ∀ v, F.Close w v → Bel p v → p v

theorem safe_knowledge_is_factive {W : Type u} (F : SafetyFrame W)
    (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (w : W) :
    SafeKnowledge F Bel p w → p w := by
  rintro ⟨hBel, hSafe⟩
  exact hSafe w (F.close_refl w) hBel

/-- Any S5 epistemic frame embeds directly as a SafetyFrame (simply forgetting transitivity). -/
def SafetyFrame.ofS5 {W : Type u} {Agent : Type v} (M : S5Epistemic W Agent) (a : Agent) :
    SafetyFrame W where
  Close := M.KRel a
  close_refl := M.k_refl a

/-
@entry
id: 1.6
kind: theorem
volume: I
lean_name: Ethica.Epistemology.s5_embeds_into_fallibilist_safety
depends: [0.2, 0.3, 1.5]
title_zh: 放松第一条理想假设：从 S5 走向带着感官误差的可错知识
title_en: Relaxing Transitivity: How S5 Embeds Into Fallibilist Safety
thesis_zh: 只要放松“分辨关系必须传递”这一条理想假设，S5 就自然扩展为能够容纳感官误差的安全知识体系——S5 正是它在误差归零时的严格特例。
thesis_en: Dropping transitivity generalizes S5 into fallibilist modal safety: every S5 knowledge frame embeds directly as a special case when margins of error shrink to zero, while the broader model accommodates real perceptual limits.
prose_zh: |
  S5 很干净，但它把世界切得过于锋利，容不下现实感官的微小误差。现在，我们**只放松一条假设**——不再强制要求“相近关系”具备传递性，只保留自反性，并用“在所有相近状态里凡相信皆为真”（安全条件）来刻画知识。

  这一步不是另起炉灶推翻 S5，而是**向上兼容的扩展**：
  - 当误差消失、相近关系恢复传递时，任何 S5 知识模型都直接还原为一个安全知识模型（凡 S5 意义下的知识，自动满足安全知识，且保持真理性）；
  - 当感官存在误差时（如三状态估树高链），系统依然保住真理性、依然排除停摆之钟式的运气，只是不再强求“知道就一定知道自己知道”，从而自然容纳了有限主体的认知谦逊。
prose_en: |
  S5 assumes razor-sharp partitions with zero sensory blur. Relaxing a single postulate—dropping transitivity while keeping reflexivity—generalizes S5 into modal safety.

  This is a strict generalization rather than a rival camp: every S5 model embeds directly into a `SafetyFrame` (with S5 knowledge entailing safe knowledge), while the enlarged framework also admits non-transitive margin-of-error frames that capture epistemic humility.
formal_zh: 证明嵌套还原定理：（1）对任意 S5 框架 `M`，其嵌入的 `SafetyFrame.ofS5 M a` 满足 `Knows M a p w → SafeKnowledge (SafetyFrame.ofS5 M a) (Knows M a) p w`；（2）同时存在非传递的安全框架满足真理性但拒绝传递性。
formal_en: Proves (1) every S5 frame embeds into `SafetyFrame` preserving knowledge as `SafeKnowledge`, and (2) strictly non-transitive `SafetyFrame`s exist where factivity still holds.
@end
-/
theorem s5_embeds_into_fallibilist_safety :
    (∀ {W Agent : Type} (M : S5Epistemic W Agent) (a : Agent) (p : WorldProp W) (w : W),
      Knows M.toEpistemicFrame a p w →
      SafeKnowledge (SafetyFrame.ofS5 M a) (Knows M.toEpistemicFrame a) p w) ∧
    (∃ F : SafetyFrame HeightWorld,
      (∀ Bel p w, SafeKnowledge F Bel p w → p w) ∧ ¬ IsTransitive F.Close) := by
  constructor
  · intro W Agent M a p w hK
    refine ⟨hK, ?_⟩
    intro v hClose _
    exact hK v hClose
  · refine ⟨⟨marginRel, marginRel_refl⟩,
            fun Bel p w h => safe_knowledge_is_factive ⟨marginRel, marginRel_refl⟩ Bel p w h, ?_⟩
    intro hTrans
    exact hTrans .h100 .h101 .h102 trivial trivial

/-! ### Layer 3: Relaxing Binary Cutoffs (Binary Certainty ⊂ Graded Credence) & Three Core Laws -/

/-- A finite discrete probability / credence space represented by exact natural-number weights. -/
structure CredenceSpace (W : Type u) where
  states : List W
  weight : W → Nat

/-- Total weight of all states in the space. -/
def totalWeight {W : Type u} (C : CredenceSpace W) : Nat :=
  C.states.foldl (fun acc w => acc + C.weight w) 0

/-- Weight assigned to a decidable event `E`. -/
def eventWeight {W : Type u} (C : CredenceSpace W) (E : W → Bool) : Nat :=
  C.states.foldl (fun acc w => acc + if E w then C.weight w else 0) 0

/-- Bayesian conditioning: zero out weights of all states inconsistent with evidence `H`. -/
def conditionOn {W : Type u} (C : CredenceSpace W) (H : W → Bool) : CredenceSpace W where
  states := C.states
  weight := fun w => if H w then C.weight w else 0

private theorem foldl_sum_add {W : Type u} (xs : List W) (f g : W → Nat) (a b : Nat) :
    xs.foldl (fun acc w => acc + f w) a + xs.foldl (fun acc w => acc + g w) b =
    xs.foldl (fun acc w => acc + (f w + g w)) (a + b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h := ih (a + f x) (b + g x)
    have hEq : (a + f x) + (b + g x) = (a + b) + (f x + g x) := by omega
    rw [hEq] at h
    exact h

private theorem foldl_sum_eq_of_pointwise {W : Type u} (xs : List W) (f g : W → Nat) (acc : Nat)
    (h : ∀ w ∈ xs, f w = g w) :
    xs.foldl (fun a w => a + f w) acc = xs.foldl (fun a w => a + g w) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact ih (acc + g x) (fun w hw => h w (List.mem_cons_of_mem x hw))

private theorem foldl_sum_le_of_pointwise {W : Type u} (xs : List W) (f g : W → Nat) (a b : Nat)
    (hab : a ≤ b) (h : ∀ w ∈ xs, f w ≤ g w) :
    xs.foldl (fun acc w => acc + f w) a ≤ xs.foldl (fun acc w => acc + g w) b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := h x List.mem_cons_self
    exact ih (a + f x) (b + g x) (by omega) (fun w hw => h w (List.mem_cons_of_mem x hw))

/-- Complementation law: the weight of `E` and `¬E` always sums to `totalWeight`. -/
theorem credence_complement {W : Type u} (C : CredenceSpace W) (E : W → Bool) :
    eventWeight C E + eventWeight C (fun w => !E w) = totalWeight C := by
  unfold eventWeight totalWeight
  rw [foldl_sum_add]
  have hfn : (fun acc w => acc + ((if E w then C.weight w else 0) + (if (!E w) then C.weight w else 0)))
           = (fun acc w => acc + C.weight w) := by
    funext acc w
    cases E w <;> simp
  rw [hfn]

/-
@entry
id: 1.7
kind: theorem
volume: I
lean_name: Ethica.Epistemology.binary_certainty_is_credence_one
depends: [0.4, 1.6]
title_zh: 放松第二条理想假设：从非黑即白的“知或不知”走向概率置信度
title_en: Relaxing Binary Cutoffs: Binary Certainty as Credence Equal to 1
thesis_zh: 再放松一条假设——不再把认知硬切成“知道 / 不知道”两档，而是为每个可能状态分配权重（置信度）；原本的二元确知正是置信度占满 100% 时的极端特例。
thesis_en: Relaxing the all-or-nothing binary cutoff into numerical weights yields a graded credence system—where traditional binary certainty reappears precisely as the boundary case of credence equal to 1.
prose_zh: |
  走到第二层，我们已经能处理感官误差了，但仍然有一个过于理想化的假设：认为一个命题要么“知道”，要么“不知道”，非黑即白。

  现在再放松这最后一道二元限制：给每一个可能状态分一个非负权重，把一个命题的**置信度**定义为“使它成立的所有状态权重之和，占总权重的比例”。

  同样地，这并不是抛弃前面的二元逻辑，而是**再一次向上兼容的扩展**：如果一个命题在所有带正权重的可能状态里都为真（也就是前面 `Box` 意义下的确知），它的事件权重就精确等于总权重——置信度恰好是 100%。二元知识，只是连续置信光谱最右端的那一个点。

  一旦走上这一层，三条极其深刻的现实认识论规律便顺理成章地浮现出来（见 1.8 至 1.10）。
prose_en: |
  Relaxing the binary all-or-nothing assumption introduces weights over states, turning knowledge into graded credence. Again, this strictly generalizes earlier layers: whenever a proposition holds across every positively weighted state (corresponding to binary `Box` certainty), its event weight equals the full total weight—credence 1. Binary certainty is simply the endpoint of a continuous scale.
formal_zh: 证明嵌套还原定理：对任意有限权重空间 `C` 与事件 `E`，若对所有 `w ∈ C.states`，只要 `C.weight w > 0` 必有 `E w = true`（二元确知），则 `eventWeight C E = totalWeight C`（置信度为 1），且一般情形下恒满足互补律 `eventWeight C E + eventWeight C (¬E) = totalWeight C`。
formal_en: Proves that universal truth across all positively weighted states implies `eventWeight C E = totalWeight C` (credence 1), alongside general complementation.
@end
-/
theorem binary_certainty_is_credence_one {W : Type u} (C : CredenceSpace W) (E : W → Bool)
    (hAllPos : ∀ w ∈ C.states, C.weight w > 0 → E w = true) :
    eventWeight C E = totalWeight C := by
  unfold eventWeight totalWeight
  apply foldl_sum_eq_of_pointwise
  intro w hw
  by_cases hpos : C.weight w > 0
  · rw [hAllPos w hw hpos]
    simp
  · have hzero : C.weight w = 0 := by omega
    rw [hzero]
    cases E w <;> simp

/-
@entry
id: 1.8
kind: theorem
volume: I
lean_name: Ethica.Epistemology.cromwell_zero_prior_dogmatism
depends: [1.7]
title_zh: 推论一（克伦威尔法则）：为什么绝对教条在认知上不可救药？
title_en: Theorem 1 (Cromwell's Rule): Why Zero-Prior Dogmatism Can Never Learn
thesis_zh: 只要你一开始给某种可能性赋予了绝对的 0 权重（武断地宣称它“绝无可能”），那么无论日后出现多少强有力的证据，经过理性更新后它的置信度永远死死停在 0，一丁点也不会增长。
thesis_en: Once you assign strictly zero prior weight to a possibility, no amount of subsequent evidence can ever move its posterior weight above zero under Bayesian updating.
prose_zh: |
  十七世纪英国的克伦威尔曾给苏格兰长老会写过一句名言：“我恳求你们想一想，你们或许有可能弄错了。”统计学家把这句话提炼成了著名的**克伦威尔法则**。

  在我们的概率置信模型里，这条法则可以严格证明：如果一个人把某个非逻辑矛盾的状态权重设为 0（彻底关闭大门），那么无论后面来什么证据、更新多少轮，条件更新对它的操作都是“乘以 0 或保留 0”——它的权重永远锁死在 0。哪怕这个状态本身恰好符合所有新证据，它也再也无法被唤醒。

  这给出了一条极其清晰的理性戒律：**凡是逻辑上尚未自相矛盾的假设，都不应赋予绝对的 0 置信度。** 给哪怕极其微小的可能留下一丝非零权重，是认知系统保持自我纠错能力的最低门槛。
prose_en: |
  Oliver Cromwell famously pleaded: "I beseech you, think it possible you may be mistaken." In Bayesian epistemology, Cromwell's Rule captures why dogmatism is mathematically fatal to learning.

  If a state receives prior weight 0, conditioning on any evidence—no matter how strong or how often repeated—leaves its weight permanently stuck at 0. Keeping a tiny non-zero prior for every logically consistent hypothesis is the minimum condition for remaining corrigible by evidence.
formal_zh: 证明对任意权重空间 `C`、任意状态 `w` 与任意证据 `H`，若先验权重 `C.weight w = 0`，则条件更新后的后验权重 `(conditionOn C H).weight w = 0`；同理，若整个事件 `E` 的先验权重为 0，则对任意证据 `H` 其后验权重恒为 0。
formal_en: Proves `C.weight w = 0 → (conditionOn C H).weight w = 0` for every evidence `H`, and more generally `eventWeight C E = 0 → eventWeight (conditionOn C H) E = 0`.
@end
-/
theorem cromwell_zero_prior_dogmatism {W : Type u} (C : CredenceSpace W) (H : W → Bool) :
    (∀ w, C.weight w = 0 → (conditionOn C H).weight w = 0) ∧
    (∀ E, eventWeight C E = 0 → eventWeight (conditionOn C H) E = 0) := by
  constructor
  · intro w h0
    simp [conditionOn, h0]
  · intro E hE0
    have hle : eventWeight (conditionOn C H) E ≤ eventWeight C E := by
      unfold eventWeight conditionOn
      apply foldl_sum_le_of_pointwise _ _ _ _ _ (Nat.le_refl 0)
      intro w _
      dsimp only
      cases E w <;> cases H w <;> simp
    omega

/-
@entry
id: 1.9
kind: theorem
volume: I
lean_name: Ethica.Epistemology.bayesian_order_invariance
depends: [1.7]
title_zh: 推论二（顺序无关律）：为什么理性判断不应受“先入为主”左右？
title_en: Theorem 2 (Order Invariance): Rational Updating Does Not Depend on Arrival Order
thesis_zh: 先看到证据甲、再看到证据乙，与先看到证据乙、再看到证据甲，经过理性更新后得到的最终置信分布完全一致——只要信息的先后顺序改变了你的结论，就说明判断中混入了非理性偏差。
thesis_en: Conditioning on evidence A and then B produces the exact same credence distribution as conditioning on B and then A—any sensitivity to arrival order signals cognitive bias rather than rational inference.
prose_zh: |
  现实中的人极易被“第一印象”和“锚定效应”牵着走：同样的两条线索，先听见坏消息再听见好消息，往往比先听见好消息再听见坏消息更容易得出悲观结论。

  但在严格的概率更新体系里，我们可以证明一条干净的对称律：**证据更新满足交换律**。无论证据甲和证据乙以什么顺序到达，最终留存的状态与每个状态的权重都逐点完全相同。

  这条定理不仅是一个数学性质，也是一面用来检视自己思考的镜子：当你发现“如果我当初先看到另一份材料，我现在就不会这么想”时，你就立刻抓住了自己思维里的先入为主偏差。
prose_en: |
  Human judgment is notoriously vulnerable to primacy and anchoring effects: hearing bad news before good news often leaves a different impression than hearing the same two facts in reverse order.

  In rational Bayesian updating, arrival order strictly commutes: conditioning on `H1` then `H2` yields the exact same weight at every state as conditioning on `H2` then `H1`. Whenever order changes your conclusion, bias—not evidence—made the difference.
formal_zh: 证明对任意权重空间 `C` 与任意两条证据 `H1, H2`，连续条件更新满足交换律：`conditionOn (conditionOn C H1) H2 = conditionOn (conditionOn C H2) H1`。
formal_en: Proves `conditionOn (conditionOn C H1) H2 = conditionOn (conditionOn C H2) H1` for all `C`, `H1`, `H2`.
@end
-/
theorem bayesian_order_invariance {W : Type u} (C : CredenceSpace W) (H1 H2 : W → Bool) :
    conditionOn (conditionOn C H1) H2 = conditionOn (conditionOn C H2) H1 := by
  unfold conditionOn
  congr 1
  funext w
  dsimp only
  cases H1 w <;> cases H2 w <;> simp

/-
@entry
id: 1.10
kind: theorem
volume: I
lean_name: Ethica.Epistemology.bayesian_confirmation_boost
depends: [1.7, 1.8]
title_zh: 推论三（预言证实律）：为什么“敢冒风险的预言”一旦应验，最能抬升假说的可信度？
title_en: Theorem 3 (Confirmation Boost): Why Verified Risky Predictions Raise Credence
thesis_zh: 如果一个科学假说做出了明确预言（假说成立时某现象必然出现），而该现象本身并非理所当然，那么一旦实验真的观测到这个现象，假说的置信度在数学上必然严格上升。
thesis_en: When a hypothesis entails an observable prediction that is not guaranteed otherwise, observing that prediction strictly increases the hypothesis's credence.
prose_zh: |
  爱因斯坦的广义相对论预言“星光经过太阳附近会发生特定角度的偏折”。1919 年日全食观测一经证实，全世界对相对论的信心立刻大幅跃升。为什么一个预言应验，就能在逻辑上提高假说的可信度？

  原因在权重比例里一目了然：
  1. 因为假说 `E` 必然推出预言 `H`，所以观测到 `H` 时，所有支持假说 `E` 的状态全都完好无损地保留了下来（分子一点没少）；
  2. 但因为 `H` 本身并不是一句废话（在假说不成立的某些世界里，这个罕见现象原本不会出现），观测到 `H` 划掉了那些没有出现该现象的竞争状态（分母严格变小了）。

  分子不变、分母严格变小，置信度必然严格上升。更进一步看，预言原本越罕见（划掉的竞争世界越多、分母缩得越狠），一旦应验，对假说可信度的抬升幅度就越大。这正是现代科学方法“大胆假设、精确预言、实验检验”的数学内核。
prose_en: |
  When Einstein's general relativity predicted a precise deflection of starlight during a solar eclipse, observing that rare effect dramatically raised confidence in the theory.

  The mechanism is crystal clear in our credence model: because hypothesis `E` entails prediction `H`, observing `H` preserves all weight belonging to `E` (numerator unchanged), while ruling out rival states where `H` fails (denominator strictly shrinks). Hence posterior credence strictly exceeds prior credence—and the riskier (rarer) the prediction, the bigger the boost when verified.
formal_zh: 设假说 `E` 蕴含预言 `H`（凡 `E w = true` 必有 `H w = true`），假说具备非零先验（`eventWeight C E > 0`），且预言非平凡（`eventWeight C H < totalWeight C`）。以精确整数交叉相乘形式证出后验置信度严格高于先验：`eventWeight (conditionOn C H) E * totalWeight C > eventWeight C E * totalWeight (conditionOn C H)`。
formal_en: Given `E` entailing `H`, positive prior `eventWeight C E > 0`, and non-trivial `eventWeight C H < totalWeight C`, proves exact cross-multiplied strict confirmation: `eventWeight (conditionOn C H) E * totalWeight C > eventWeight C E * totalWeight (conditionOn C H)`.
@end
-/
theorem bayesian_confirmation_boost {W : Type u} (C : CredenceSpace W) (E H : W → Bool)
    (hPredicts : ∀ w ∈ C.states, E w = true → H w = true)
    (hPriorPos : eventWeight C E > 0)
    (hNonTrivial : eventWeight C H < totalWeight C) :
    eventWeight (conditionOn C H) E * totalWeight C >
    eventWeight C E * totalWeight (conditionOn C H) := by
  have hNum : eventWeight (conditionOn C H) E = eventWeight C E := by
    unfold eventWeight conditionOn
    apply foldl_sum_eq_of_pointwise
    intro w hw
    dsimp only
    cases hEw : E w
    · simp
    · rw [hPredicts w hw hEw]
      simp
  have hDen : totalWeight (conditionOn C H) = eventWeight C H := by
    unfold totalWeight eventWeight conditionOn
    rfl
  rw [hNum, hDen]
  exact Nat.mul_lt_mul_of_pos_left hNonTrivial hPriorPos

end Ethica.Epistemology
