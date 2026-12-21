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

  现在再放松这最后一道二元限制，正式引入概率数学：给每个可能状态 $w$ 赋予一个非负权重 $W(w)$，一个命题 $E$ 的**置信度（概率）**定义为所有使 $E$ 成立的状态权重之和占总权重的比例：

  $$P(E) = \frac{W(E)}{W(\Omega)}$$

  当获得新证据 $H$ 时，把所有与 $H$ 矛盾的状态权重清零，在剩下的状态中按原比例重新归一化，这就是**贝叶斯条件更新**：

  $$P(E \mid H) = \frac{P(E \cap H)}{P(H)} = \frac{P(H \mid E)\, P(E)}{P(H)}$$

  同样地，这不是抛弃前面的二元逻辑，而是向上兼容的扩展：如果一个命题在所有正权重状态里都为真（即前面 `Box` 意义下的确知），它的事件权重就精确等于总权重，对应 $P(E) = 1$。二元知识，只是连续置信区间 $[0, 1]$ 右端点上的一个特例。

  进入贝叶斯框架后，我们可以直接借助数学，看清三条极其深刻的认知规律（1.8 至 1.10）。
prose_en: |
  Relaxing the binary all-or-nothing assumption introduces weights $W(w)$ over states, defining the credence of an event $E$ as $P(E) = W(E) / W(\Omega)$. When new evidence $H$ arrives, states contradicting $H$ are zeroed out and the rest are renormalized—giving Bayes' rule:

  $$P(E \mid H) = \frac{P(E \cap H)}{P(H)} = \frac{P(H \mid E)\, P(E)}{P(H)}$$

  Again, this strictly generalizes earlier layers: whenever a proposition holds across every positively weighted state (binary `Box` certainty), its event weight equals the full total weight, recovering $P(E) = 1$ as the boundary case.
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
title_zh: 推论一（克伦威尔法则）：贝叶斯更新里的两个吸收态——$0$ 与 $1$
title_en: Theorem 1 (Cromwell's Rule): Why $0$ and $1$ Are Absorbing States in Bayesian Updating
thesis_zh: 在贝叶斯公式里，先验概率 $P(E)$ 以乘子形式直接出现在分子中；因此 $0$（绝对否定）与 $1$（绝对确信）构成了两个无法逃脱的吸收态——一旦落入其中，任何后续证据都再也无法修正你的判断。
thesis_en: Because the prior $P(E)$ enters Bayes' rule multiplicatively, both $P(E) = 0$ (dogmatic denial) and $P(E) = 1$ (dogmatic certainty) act as absorbing states that no subsequent evidence can ever revise.
prose_zh: |
  十七世纪英国的克伦威尔曾给苏格兰长老会写过一句名言：“我恳求你们想一想，你们或许有可能弄错了。”把这句话放进贝叶斯公式，它的数学结构一眼就能看穿：

  $$P(E \mid H) = \frac{P(H \mid E)}{P(H)} \cdot P(E)$$

  注意右边的乘子结构——证据 $H$ 对假说 $E$ 的全部支持力度，都体现在似然比 $\dfrac{P(H \mid E)}{P(H)}$ 上，但它最终必须**乘以先验 $P(E)$**。由此立刻产生两个对称的“吸收态（Absorbing States）”：
  - **绝对否定（$P(E) = 0$）**：哪怕新证据把似然比放大了一百万倍，$10^6 \times 0$ 依然等于 $0$。只要一开始把某个可能状态武断地设为 $0$，此后无论证据多强、更新多少轮，它的后验概率永远停在 $0$。
  - **绝对盲信（$P(E) = 1$）**：说一件事概率为 $1$，等价于说它的反面 $\neg E$ 概率为 $0$。因此，只要不出现把总权重彻底归零的逻辑崩溃，任意相容证据更新后，$P(E \mid H)$ 依然恒等于 $1$——任何反常迹象都无法松动它。

  这就是克伦威尔法则的真正分量：在认知动力学上，$0$ 和 $1$ 是**永久关闭学习通道的死点**。除了逻辑上已经自相矛盾的命题（必须给 $0$）和逻辑永真式（必须给 $1$），对一切经验世界里的可能性，理性主体都应当把先验严格保留在开区间 $(0, 1)$ 之内，为未来的纠错留出余地。
prose_en: |
  Look directly at Bayes' rule:

  $$P(E \mid H) = \frac{P(H \mid E)}{P(H)} \cdot P(E)$$

  All evidential force sits inside the likelihood ratio $P(H \mid E) / P(H)$, which multiplies the prior $P(E)$. Consequently, both endpoints of $[0, 1]$ become **absorbing states**:
  - If $P(E) = 0$, even a million-fold likelihood ratio leaves $P(E \mid H) = 0$.
  - Symmetrically, if $P(E) = 1$, then $P(\neg E) = 0$, so every compatible observation leaves $P(E \mid H) = 1$.

  Cromwell's Rule therefore draws a sharp epistemic discipline: reserve $0$ and $1$ strictly for logical contradictions and tautologies, and keep every empirical hypothesis inside the open interval $(0, 1)$ so evidence can still correct you.
formal_zh: 对任意权重空间 `C` 与证据 `H`，同时证出两个吸收态定理：（1）零先验吸收：若 `eventWeight C E = 0`，则 `eventWeight (conditionOn C H) E = 0`；（2）满先验吸收：若 `eventWeight C E = totalWeight C`（即 $P(E) = 1$），则 `eventWeight (conditionOn C H) E = totalWeight (conditionOn C H)`（后验仍保持为 $1$）。
formal_en: Proves both absorbing-state laws: (1) `eventWeight C E = 0 → eventWeight (conditionOn C H) E = 0`, and (2) `eventWeight C E = totalWeight C → eventWeight (conditionOn C H) E = totalWeight (conditionOn C H)`.
@end
-/
theorem cromwell_zero_prior_dogmatism {W : Type u} (C : CredenceSpace W) (H : W → Bool) :
    (∀ w, C.weight w = 0 → (conditionOn C H).weight w = 0) ∧
    (∀ E, eventWeight C E = 0 → eventWeight (conditionOn C H) E = 0) ∧
    (∀ E, eventWeight C E = totalWeight C →
      eventWeight (conditionOn C H) E = totalWeight (conditionOn C H)) := by
  have hZero : ∀ E, eventWeight C E = 0 → eventWeight (conditionOn C H) E = 0 := by
    intro E hE0
    have hle : eventWeight (conditionOn C H) E ≤ eventWeight C E := by
      unfold eventWeight conditionOn
      apply foldl_sum_le_of_pointwise _ _ _ _ _ (Nat.le_refl 0)
      intro w _
      dsimp only
      cases E w <;> cases H w <;> simp
    omega
  refine ⟨fun w h0 => by simp [conditionOn, h0], hZero, ?_⟩
  intro E hE1
  have hNotZero : eventWeight C (fun w => !E w) = 0 := by
    have hComp := credence_complement C E
    omega
  have hNotPostZero : eventWeight (conditionOn C H) (fun w => !E w) = 0 :=
    hZero (fun w => !E w) hNotZero
  have hCompPost := credence_complement (conditionOn C H) E
  omega

/-
@entry
id: 1.9
kind: theorem
volume: I
lean_name: Ethica.Epistemology.bayesian_order_invariance
depends: [1.7]
title_zh: 推论二（贝叶斯顺序无关律）：分步更新等价于联合更新，与到达顺序无关
title_en: Theorem 2 (Order Invariance): Sequential Updating Equals Joint Updating
thesis_zh: 在贝叶斯更新中，先看到证据 $H_1$ 再看到 $H_2$、先看到 $H_2$ 再看到 $H_1$、以及一次性同时看到 $H_1 \cap H_2$，三者得到的后验概率分布严格相等——理性信念只取决于掌握了哪些证据，与叙事顺序无关。
thesis_en: Under Bayesian conditioning, updating on $H_1$ then $H_2$, on $H_2$ then $H_1$, or jointly on $H_1 \cap H_2$ all produce the exact same posterior distribution—rational belief is path-independent.
prose_zh: |
  用贝叶斯公式把连续两次更新写出来，就能看到一条非常深刻的结构性质——**路径无关性（Path Independence）**。

  设先观测到 $H_1$，得到中间后验 $P_1(\cdot) = P(\cdot \mid H_1)$；接着以 $P_1$ 为新的先验，再观测到 $H_2$，得到：

  $$P_2(E) = P_1(E \mid H_2) = \frac{P(E \cap H_1 \cap H_2) / P(H_1)}{P(H_1 \cap H_2) / P(H_1)} = \frac{P(E \cap H_1 \cap H_2)}{P(H_1 \cap H_2)} = P(E \mid H_1 \cap H_2)$$

  中间的 $P(H_1)$ 恰好上下约掉了！由此直接得到两条合二为一的结论：
  1. **结合律（分步更新 = 联合更新）**：昨天得到一条线索、今天再得到一条线索，和你今天一口气同时拿到两条线索，最终得出的置信度一模一样。这说明贝叶斯后验分布本身就是一个**充分统计量**——它已经无损压缩了全部历史证据，更新时不需要翻回最初的原始记录。
  2. **交换律（到达顺序无关）**：因为集合交集满足 $H_1 \cap H_2 = H_2 \cap H_1$，所以先听坏消息再听好消息，与先听好消息再听坏消息，在理性更新下必须得出完全相同的判断。

  反过来看现实中的心理学现象（第一印象、锚定效应、公关里的“先发制人”）：只要调整同一批证据的呈现顺序就能左右你的结论，就精确证明了你的判断过程偏离了贝叶斯一致性。
prose_en: |
  Writing out two consecutive Bayesian updates reveals **path independence**:

  $$P_1(E \mid H_2) = \frac{P(E \cap H_1 \cap H_2) / P(H_1)}{P(H_1 \cap H_2) / P(H_1)} = P(E \mid H_1 \cap H_2)$$

  The intermediate normalizer $P(H_1)$ cancels out completely. Two deep consequences follow together:
  1. **Sequential = Joint updating**: the current posterior is a sufficient statistic compressing all prior evidence without loss.
  2. **Commutativity**: since $H_1 \cap H_2 = H_2 \cap H_1$, arrival order cannot alter rational belief. Any sensitivity to presentation order (anchoring or primacy) diagnoses a departure from Bayesian coherence.
formal_zh: 同时证出贝叶斯条件更新的交换律与联合等价律：`conditionOn (conditionOn C H1) H2 = conditionOn (conditionOn C H2) H1` 且 `conditionOn (conditionOn C H1) H2 = conditionOn C (fun w => H1 w && H2 w)`。
formal_en: Proves both commutativity (`conditionOn (conditionOn C H1) H2 = conditionOn (conditionOn C H2) H1`) and sequential-joint equivalence (`conditionOn (conditionOn C H1) H2 = conditionOn C (fun w => H1 w && H2 w)`).
@end
-/
theorem bayesian_order_invariance {W : Type u} (C : CredenceSpace W) (H1 H2 : W → Bool) :
    conditionOn (conditionOn C H1) H2 = conditionOn (conditionOn C H2) H1 ∧
    conditionOn (conditionOn C H1) H2 = conditionOn C (fun w => H1 w && H2 w) := by
  constructor
  · unfold conditionOn
    congr 1
    funext w
    dsimp only
    by_cases h1 : H1 w = true <;> by_cases h2 : H2 w = true <;> simp [h1, h2]
  · unfold conditionOn
    congr 1
    funext w
    dsimp only
    by_cases h1 : H1 w = true <;> by_cases h2 : H2 w = true <;> simp [h1, h2]

/-
@entry
id: 1.10
kind: theorem
volume: I
lean_name: Ethica.Epistemology.bayesian_confirmation_boost
depends: [1.7, 1.8]
title_zh: 推论三（预言证实律与信息论的呼应）：越罕见的预言，携带的信息量越大
title_en: Theorem 3 (Confirmation Boost & Information Theory): Rarer Predictions Carry More Information
thesis_zh: 当假说 $E$ 必然推出预言 $H$ 时，观测到 $H$ 会把假说的置信度放大 $1 / P(H)$ 倍——取对数后，放大增量恰好等于香农信息论中事件 $H$ 的自信息量 $I(H) = -\log_2 P(H)$。
thesis_en: When a hypothesis $E$ entails prediction $H$, observing $H$ multiplies credence by $1 / P(H)$—which on a logarithmic scale equals Shannon's self-information (surprisal) $I(H) = -\log_2 P(H)$.
prose_zh: |
  爱因斯坦的广义相对论预言“星光经过太阳附近会发生特定角度的偏折”。1919 年日全食观测一经证实，科学界对相对论的信心大幅跃升。把贝叶斯公式写出来，这件事立刻就和**香农信息论**遥相呼应。

  假说 $E$ 必然推出预言 $H$，意味着在假说成立的前提下，现象 $H$ 必然发生，即 $P(H \mid E) = 1$。代入贝叶斯公式：

  $$P(E \mid H) = \frac{P(H \mid E)\, P(E)}{P(H)} = \frac{1}{P(H)} \cdot P(E)$$

  只要 $H$ 不是必然发生的废话（$0 < P(H) < 1$），放大倍数 $\dfrac{1}{P(H)} > 1$，因此 $P(E \mid H) > P(E)$ 严格成立。更迷人的是对等式两边取以 2 为底的对数：

  $$\log_2 P(E \mid H) - \log_2 P(E) = -\log_2 P(H) = I(H)$$

  等式右边的 **$I(H) = -\log_2 P(H)$**，正是香农信息论中事件 $H$ 的**自信息量（Surprisal，单位：比特）**！

  这一等式把科学哲学（波普尔的“大胆猜想与可证伪性”）和信息论接成了同一枚硬币的两面：
  - 如果一个理论只预言平淡无奇的必然事件（$P(H) \approx 1$），它的信息量 $I(H) \approx 0\text{ bit}$，哪怕应验一万次，对假说的置信度也几乎没有抬升（算命里的“万金油预言”之所以廉价，数学根源就在这里）；
  - 如果一个理论敢于预言一个事前极罕见的现象（例如 $P(H) = \frac{1}{1024}$，自信息量 $I(H) = 10\text{ bit}$），一旦实验测到它，假说的置信度会直接放大 $1024$ 倍。

  在下面的 Lean 证明里，我们不仅证出了单个预言的严格抬升（$P(E \mid H) > P(E)$），还同时证出了**信息量单调比较定理**：如果同一假说预言了两个现象 $H_1$ 和 $H_2$，且 $H_1$ 更罕见（$P(H_1) < P(H_2)$，即 $I(H_1) > I(H_2)$），那么观测到 $H_1$ 带来的后验置信度严格高于观测到 $H_2$（$P(E \mid H_1) > P(E \mid H_2)$）。
prose_en: |
  If hypothesis $E$ entails prediction $H$, then $P(H \mid E) = 1$, and Bayes' rule simplifies dramatically:

  $$P(E \mid H) = \frac{1}{P(H)} \cdot P(E)$$

  Taking base-2 logarithms connects confirmation theory directly to **Shannon information theory**:

  $$\log_2 P(E \mid H) - \log_2 P(E) = -\log_2 P(H) = I(H)$$

  The log-credence gain equals Shannon's **self-information (surprisal)** $I(H)$ of the observation! Safe, trivial predictions ($P(H) \approx 1$, $I(H) \approx 0$ bits) barely budge confidence, while bold, risky predictions ($P(H) \ll 1$, high $I(H)$) deliver massive confirmation when observed. Lean proves both strict confirmation ($P(E \mid H) > P(E)$) and the comparative monotonicity law: if $H_1$ is strictly rarer than $H_2$, then $P(E \mid H_1) > P(E \mid H_2)$.
formal_zh: 联合证出两项精确整数交叉相乘定理：（1）严格证实抬升：若 `E` 蕴含 `H`、`eventWeight C E > 0` 且 `eventWeight C H < totalWeight C`，则 `P(E | H) > P(E)`；（2）信息量单调比较：若 `E` 同时蕴含 `H1` 与 `H2` 且 `eventWeight C H1 < eventWeight C H2`（即 $P(H_1) < P(H_2)$、自信息量 $I(H_1) > I(H_2)$），则 `P(E | H1) > P(E | H2)`。
formal_en: Proves both exact cross-multiplied theorems: (1) strict boost `P(E | H) > P(E)` when `E` entails non-trivial `H`, and (2) comparative information monotonicity: if `E` entails both `H1` and `H2` with `eventWeight C H1 < eventWeight C H2`, then `P(E | H1) > P(E | H2)`.
@end
-/
theorem bayesian_confirmation_boost {W : Type u} (C : CredenceSpace W) (E H1 H2 : W → Bool)
    (hPred1 : ∀ w ∈ C.states, E w = true → H1 w = true)
    (hPred2 : ∀ w ∈ C.states, E w = true → H2 w = true)
    (hPriorPos : eventWeight C E > 0)
    (hNonTrivial1 : eventWeight C H1 < totalWeight C)
    (hRarer : eventWeight C H1 < eventWeight C H2) :
    (eventWeight (conditionOn C H1) E * totalWeight C >
     eventWeight C E * totalWeight (conditionOn C H1)) ∧
    (eventWeight (conditionOn C H1) E * totalWeight (conditionOn C H2) >
     eventWeight (conditionOn C H2) E * totalWeight (conditionOn C H1)) := by
  have hNum1 : eventWeight (conditionOn C H1) E = eventWeight C E := by
    unfold eventWeight conditionOn
    apply foldl_sum_eq_of_pointwise
    intro w hw
    dsimp only
    cases hEw : E w
    · simp
    · rw [hPred1 w hw hEw]
      simp
  have hNum2 : eventWeight (conditionOn C H2) E = eventWeight C E := by
    unfold eventWeight conditionOn
    apply foldl_sum_eq_of_pointwise
    intro w hw
    dsimp only
    cases hEw : E w
    · simp
    · rw [hPred2 w hw hEw]
      simp
  have hDen1 : totalWeight (conditionOn C H1) = eventWeight C H1 := rfl
  have hDen2 : totalWeight (conditionOn C H2) = eventWeight C H2 := rfl
  rw [hNum1, hNum2, hDen1, hDen2]
  exact ⟨Nat.mul_lt_mul_of_pos_left hNonTrivial1 hPriorPos,
         Nat.mul_lt_mul_of_pos_left hRarer hPriorPos⟩

end Ethica.Epistemology
