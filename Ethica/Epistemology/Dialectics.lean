/-
  Ethica.Epistemology.Dialectics
  ===============================
  Volume I: Meta-Epistemology via Elimination and Consistent Branch Classification.

  Rather than asserting a single definition of knowledge upfront, we proceed by
  internal elimination from the simplest candidate upward:
    1.1 Pure Subjective Belief       -> eliminated (tolerates contradiction as "knowledge")
    1.2 True Belief                  -> eliminated (cannot separate insight from lucky guess)
    1.3 Justified True Belief (JTB)  -> eliminated (Gettier stopped-clock countermodel)
    1.4 Omniscient / Luminous Ideal  -> eliminated (Fitch collapse & margin-of-error refutation)

  Elimination forces epistemology to branch into three distinct, provably consistent
  systems, each with its own scope and trade-off:
    1.5 Branch E-I  : Ideal Error-Free Epistemology (S5)
    1.6 Branch E-II : Finite Margin-of-Error Fallibilism (non-transitive safety)
    1.7 Branch E-III: Graded Credence & Bayesian Conditioning (finite weight model)
-/

import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Epistemology.Basic
import Ethica.Audits.Gettier
import Ethica.Audits.FitchParadox
import Ethica.Audits.MooreAndKK

namespace Ethica.Epistemology

open Ethica.Core

/-! ### Stage 1: Eliminating Pure Subjective Belief -/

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

  Follow that assumption one step forward. Suppose person A believes it is raining outside while person B believes it is not. If belief alone constituted knowledge, two incompatible statements would simultaneously qualify as knowledge. Since the world cannot both be raining and not raining in the same state, pure belief collapses and forces our first requirement: knowledge must track truth.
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

/-! ### Stage 2: Eliminating Mere True Belief -/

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
  After ruling out bare belief, the next natural candidate is true belief: you believe a claim, and it turns out to be true.

  Yet imagine guessing "heads" before a fair coin is uncovered, and getting lucky. Under the exact same epistemic conditions, the coin could just as easily have landed tails, leaving your belief false. Mere true belief cannot separate knowledge from luck, forcing the next step: requiring justification or reasons—Plato's classical Justified True Belief (JTB).
formal_zh: 在双状态硬币模型 `Bool` 上构造反模型：主体的盲猜信念在 `true` 状态下为真（满足真信念），但在无认知区分的状态 `false` 下依然保持同一信念却为假。
formal_en: Two-state coin countermodel showing that an agent holding a blind true belief at `true` holds the same belief falsely at the indistinguishable state `false`.
@end
-/
theorem true_belief_vulnerable_to_luck :
    ∃ (W : Type) (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (wGood wBad : W),
      (p wGood ∧ Bel p wGood) ∧ (¬ p wBad ∧ Bel p wBad) :=
  ⟨Bool, fun _ _ => True, fun b => b = true, true, false,
    ⟨rfl, trivial⟩, ⟨Bool.noConfusion, trivial⟩⟩

/-! ### Stage 3: Eliminating Justified True Belief (Gettier) -/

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
  Justified True Belief stood for two millennia until Russell and Gettier's stopped-clock counterexample: you read a normally reliable clock showing 12:00 at actual noon, unaware it stopped twelve hours earlier.

  All three conditions—belief, truth, and ordinary justification—are met, yet your belief is right only by coincidence. In an indistinguishable state where it is 3:00, the same evidence leads to error. JTB is thus eliminated, pushing epistemology toward modal stability across nearby states.
formal_zh: 直接调用停摆之钟三状态反模型，证伪经典 JTB 命题 `∀ p w, JTB p w → Knows p w`。
formal_en: Refutes `∀ p w, JTB p w → Knows p w` via the 3-state stopped-clock countermodel (`jtb_does_not_imply_knowledge`).
@end
-/
theorem jtb_eliminated_by_gettier :
    ¬ (∀ p w, JTB (Believes clockFrame ()) clockJustified p w → Knows clockFrame () p w) :=
  jtb_does_not_imply_knowledge

/-! ### Stage 4: Eliminating Ideal Omniscience & Unconditional Luminosity -/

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

  这两个困境说明，并不存在一套放之四海而皆准的“单一完美知识模型”。取决于我们面对的是抽象推理、现实感官还是统计风险，认识论自然分化为三条各自自洽的路径。
prose_en: |
  Trying to fix JTB with overly strong idealizations hits two sharp walls:

  First, **Fitch's Paradox**: under classical logic, the seemingly modest principle "every truth is knowable" deductively collapses into "every truth is already known," because the sentence "P is true and unknown" can never be known.

  Second, **Williamson's margin-of-error chain**: as soon as perception has even a small margin of error, indistinguishability loses transitivity (Section 0.3), breaking the principle that knowing automatically yields knowing that you know.

  With the single omniscient-transparent ideal eliminated, epistemology naturally branches into distinct consistent systems.
formal_zh: 联合证出两项排除结论：（1）任意 `FitchSystem` 中可知性原则必导出全知；（2）在自反、对称但非传递的 ±1 误差链 `marginRel` 上，KK 原理 `K p → K K p` 失效。
formal_en: Jointly certifies (1) Fitch's collapse of knowability into omniscience on any `FitchSystem`, and (2) failure of unconditional KK on the reflexive, symmetric, non-transitive margin-of-error frame `marginRel`.
@end
-/
theorem ideal_omniscience_and_luminosity_excluded :
    (∀ {W : Type} (S : FitchSystem W),
      (∀ p w, p w → S.Poss (S.K p) w) → ∀ p w, p w → S.K p w) ∧
    ¬ (∀ p w, Box marginRel p w → Box marginRel (Box marginRel p) w) :=
  ⟨fun S h => fitch_omniscience_collapse S h, kk_fails_without_transitivity⟩

/-! ### Stage 5: Consistent Epistemic Branches After Elimination -/

/-
@entry
id: 1.5
kind: theorem
volume: I
lean_name: Ethica.Epistemology.branch_s5_consistent
depends: [0.2, 0.3, 0.4, 1.4]
title_zh: 第一条路：没有误差的理想推理系统（S5）
title_en: Path E-I: Ideal Error-Free Reasoning (S5)
thesis_zh: 如果明确限定在没有感官模糊的抽象推理或离散信息环境中，要求分辨关系同时满足自反、对称与传递（S5 系统）是完全逻辑相容的。
thesis_en: When explicitly scoped to error-free domains such as pure deduction or discrete partitions, an equivalence-relation knowledge system (S5) is provably consistent.
prose_zh: |
  S5 系统并不是错误的，它只是不能被拿去硬套存在模糊误差的肉眼感知。只要把适用边界划清楚，它依然是一套极其干净、内部完全自洽的系统。

  在 S5 分支中，世界状态被严格划分成一个个互不重叠的清晰格子（等价类），没有模糊过渡带。因此它同时满足真理性、正自省和负自省。
  - **适用范围**：纯数学推理、密码学协议、离散信息博弈（如纸牌与公共宣告谜题）。
  - **必须承担的代价**：无法直接描述存在连续测量误差的现实感官经验。
prose_en: |
  Eliminating S5 as a universal theory of messy human perception does not make S5 inconsistent—it simply clarifies its true domain.

  In Branch E-I, states are partitioned cleanly without fuzzy boundaries, so veridicality, positive introspection, and negative introspection all hold together. Its domain is abstract deduction and discrete information games; its trade-off is that it cannot model gradual sensory margins of error.
formal_zh: 构造显式两状态等价关系模型，证明存在满足 `S5Epistemic`（自反、传递、对称）且真理性与正负自省全部成立的相容认知系统。
formal_en: Exhibits a concrete 2-state equivalence model witnessing `ConsistentSystem` for `S5Epistemic`, satisfying veridicality and both introspection axioms.
@end
-/
theorem branch_s5_consistent :
    ConsistentSystem (fun (M : S5Epistemic Bool Unit) =>
      (∀ p w, Knows M.toEpistemicFrame () p w → p w) ∧
      (∀ p w, Knows M.toEpistemicFrame () p w →
        Knows M.toEpistemicFrame () (Knows M.toEpistemicFrame () p) w)) := by
  let M : S5Epistemic Bool Unit := {
    KRel := fun _ w v => w = v
    BRel := fun _ w v => w = v
    k_refl := fun _ _ => rfl
    k_trans := fun _ _ _ _ h1 h2 => h1.trans h2
    k_symm := fun _ _ _ h => h.symm
  }
  exact ⟨M, fun p w => knowledge_implies_truth M () p w,
            fun p w => positive_introspection M () p w⟩

/-
@entry
id: 1.6
kind: theorem
volume: I
lean_name: Ethica.Epistemology.branch_fallibilist_consistent
depends: [0.2, 0.3, 1.4]
title_zh: 第二条路：带着感官误差的可靠知识（可错论安全系统）
title_en: Path E-II: Reliable Knowledge Under Margins of Error (Fallibilism)
thesis_zh: 放弃传递性、只保留“相近关系”的自反与对称，并以“在相近状态中稳定不出错”刻画知识，便得到一套能够容纳感官误差与认知谦逊的相容系统。
thesis_en: Dropping transitivity while keeping reflexivity and symmetry yields a consistent fallibilist system: knowledge is stable truth across nearby states, naturally accommodating perceptual limits.
prose_zh: |
  如果对象不是抽象符号，而是有感官误差的真实观察者，就必须放弃 S5 的传递性。在这一分支里，我们只要求“相近关系”满足自反与对称，并把知识刻画为**模态安全**：不仅此刻为真，而且在所有相近状态里凡做出同一判断都不会错。

  这一系统在逻辑上同样完全自洽，我们用三状态误差模型直接证明了它的相容性：
  - **它保住了什么**：知识必然为真，且排除了停摆之钟式的认知运气；
  - **它放弃了什么**：放弃了“知道就一定知道自己知道”（二阶透明性），接受有限理性主体的认知谦逊。
prose_en: |
  To model real observers with imperfect perception, we drop transitivity and define knowledge via modal safety: a belief that stays true across all nearby states.

  A concrete 3-state margin-of-error model proves this branch consistent. It preserves factivity and excludes Gettier luck, while explicitly giving up Cartesian self-transparency.
formal_zh: 定义非传递安全框架 `SafetyFrame` 与安全知识 `SafeKnowledge`，在三状态误差模型上证出该系统逻辑相容：安全知识恒满足真理性，同时不强制二阶自省。
formal_en: Defines `SafetyFrame` and `SafeKnowledge`, proving consistency on the 3-state margin-of-error model: factivity holds universally while second-order KK fails.
@end
-/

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

theorem branch_fallibilist_consistent :
    ConsistentSystem (fun (F : SafetyFrame HeightWorld) =>
      (∀ Bel p w, SafeKnowledge F Bel p w → p w) ∧
      ¬ IsTransitive F.Close) := by
  let F : SafetyFrame HeightWorld := {
    Close := marginRel
    close_refl := marginRel_refl
  }
  refine ⟨F, fun Bel p w h => safe_knowledge_is_factive F Bel p w h, ?_⟩
  intro hTrans
  exact hTrans .h100 .h101 .h102 trivial trivial

/-
@entry
id: 1.7
kind: theorem
volume: I
lean_name: Ethica.Epistemology.branch_credence_consistent
depends: [0.1, 1.4]
title_zh: 第三条路：放弃非黑即白，用概率刻画置信度
title_en: Path E-III: Beyond Binary Knowledge — Graded Credence & Bayesian Updating
thesis_zh: 第三条出路是干脆放弃非黑即白的“知或不知”二元划分，引入数学权重为每种可能状态赋予连续的置信程度，并随新证据按比例重新分配权重。
thesis_en: A third consistent branch abandons all-or-nothing binary knowledge altogether, assigning numerical weights to states and updating degrees of belief proportionally as evidence arrives.
prose_zh: |
  前两条分支（S5 与可错安全知识）仍然把认知看作“知道 / 不知道”的二元开关。但在科学实验、医学诊断和日常决策里，人们更多时候是在说“我有八成把握”“新数据把可能性从一半提到了九成”。

  为此，我们引入基础概率数学（用有限状态上的正整数权重来表示精确比例，避免实数近似）：
  - 每个可能状态分得一个非负权重，一个命题的**置信度**就是所有使它成立的状态权重之和占总权重的比例；
  - 当获得一条新证据时，把与证据矛盾的状态权重清零，在剩下的状态里按原有比例重新归一化（这就是**贝叶斯条件更新**）。

  这一分支完全逻辑相容，满足互补律（一件事和它的反面置信度加起来恒等于 1）和证据确信律（一旦观察到某证据，该证据的条件置信度必然升为 100%）。
  - **它获得的优势**：能精细度量不确定性，不再受困于“差一英寸算不算知道”的二元截断；
  - **它必须付出的代价**：开始推演之前，主体必须先给出初始先验权重——而先验本身从哪里来，无法仅由概率公理决定。
prose_en: |
  Both S5 and fallibilist safety still treat knowledge as binary. In science, medicine, and everyday risk, reasoning is graded: "80% confident," or "new evidence raises the odds."

  Branch E-III introduces a finite mathematical credence space using exact integer weights over states. The credence of a proposition is the total weight of states where it holds divided by total weight; conditioning on evidence zeros out contradicting states and renormalizes the rest (Bayesian updating). This branch is provably consistent—satisfying complementation and certainty of observed evidence—at the trade-off of requiring an initial prior distribution from outside the calculus.
formal_zh: 定义有限状态权重空间 `CredenceSpace`、事件权重 `eventWeight` 与贝叶斯条件更新 `conditionOn`；构造非退化相容模型，证出总权重守恒（互补律）以及条件更新后证据权重与总权重相等（条件置信度达 1）。
formal_en: Defines finite weighted `CredenceSpace`, `eventWeight`, and Bayesian conditioning `conditionOn`; proves consistency alongside complementation (`eventWeight E + eventWeight ¬E = totalWeight`) and post-update certainty (`eventWeight (conditionOn E) E = totalWeight (conditionOn E)`).
@end
-/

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

/-- Bayesian certainty law: after conditioning on evidence `H`, `H` receives 100% of remaining weight. -/
theorem bayesian_evidence_certainty {W : Type u} (C : CredenceSpace W) (H : W → Bool) :
    eventWeight (conditionOn C H) H = totalWeight (conditionOn C H) := by
  unfold eventWeight totalWeight conditionOn
  have hfn : (fun acc w => acc + if H w then (if H w then C.weight w else 0) else 0)
           = (fun acc w => acc + if H w then C.weight w else 0) := by
    funext acc w
    cases H w <;> simp
  rw [hfn]

/-- Consistency witness for Branch E-III (non-trivial 2-state credence space with complementation & Bayesian update). -/
theorem branch_credence_consistent :
    ConsistentSystem (fun (C : CredenceSpace Bool) =>
      totalWeight C > 0 ∧
      (∀ E, eventWeight C E + eventWeight C (fun w => !E w) = totalWeight C) ∧
      (∀ H, eventWeight (conditionOn C H) H = totalWeight (conditionOn C H))) := by
  let C : CredenceSpace Bool := {
    states := [true, false]
    weight := fun b => if b then 3 else 7
  }
  refine ⟨C, ?_, fun E => credence_complement C E, fun H => bayesian_evidence_certainty C H⟩
  decide

end Ethica.Epistemology
