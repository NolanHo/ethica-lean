/-
  Ethica.Epistemology.DecisionTheory
  ===================================
  Volume I, Chapter 2: From Epistemology to Probability & Decision Science.

  Relaxes three laboratory assumptions of Chapter 1:
    1.11 Dutch Book Theorem (Ramsey / de Finetti) — anchoring probability axioms in real bets
    1.12 Soft Bayesian Updating & Base Rate Fallacy — noisy signals & medical diagnosis
    1.13 Value of Information (I. J. Good, 1967) — linking belief to expected utility & inquiry cost
-/

import Ethica.Epistemology.Dialectics

namespace Ethica.Epistemology

/-! ### 1.11 Dutch Book Theorem (Ramsey / de Finetti) -/

/--
  A fair-odds betting book on a binary event `E` vs `¬E`, parameterized by a common scale `D > 0`.
  - The agent prices a ticket paying `D` if `E` occurs at `qE` (implied credence `qE / D`).
  - The agent prices a ticket paying `D` if `¬E` occurs at `qNotE` (implied credence `qNotE / D`).
  - An adversary chooses integer stakes `sE, sNotE : Int` (positive = agent buys ticket, negative = agent sells).
-/
def netPayoffIfE (D qE qNotE sE sNotE : Int) : Int :=
  sE * (D - qE) - sNotE * qNotE

def netPayoffIfNotE (D qE qNotE sE sNotE : Int) : Int :=
  sNotE * (D - qNotE) - sE * qE

/-
@entry
id: 1.11
kind: theorem
volume: I
chapter: ch1_2
lean_name: Ethica.Epistemology.dutch_book_theorem
depends: [1.7]
title_zh: 荷兰赌定理：为什么置信度必须遵守概率公理？
title_en: The Dutch Book Theorem: Why Credence Must Obey Probability Axioms
thesis_zh: 只要一个人的主观置信度违背概率相加等于 1 的公理，对手就可以构造出一组按他自己报价成交的赌局，使得无论未来现实发生哪一种结果，他都必然稳赔不赚。
thesis_en: Whenever an agent's subjective betting odds violate additivity (summing to 1), an adversary can construct a bundle of bets at the agent's own prices that guarantees a strict financial loss in every possible outcome.
prose_zh: |
  在第一章里，我们直接把事件和它反面的置信度之和设为 1。一个自然的问题是：凭什么人的主观信念一定要遵守概率公理？如果我觉得“明天下雨”的置信度是 0.6，“明天不下雨”的置信度也是 0.6，不行吗？

  二十世纪哲学家拉姆齐（Frank Ramsey）与数学家德·菲内蒂（Bruno de Finetti）给出了一个极具现实力量的回答：**信念不是挂在墙上的口号，而是你愿意为之付出代价的行动倾向。**

  假设一张“如果事件 $E$ 发生就兑付 1 元，否则兑付 0 元”的彩票，你认为它的公平价格是 $q_E$；另一张“如果 $E$ 不发生就兑付 1 元”的彩票，你认为公平价格是 $q_{\neg E}$。如果你按自己的报价愿意双向成交：
  - **情况一（报价之和大于 1，$q_E + q_{\neg E} > 1$）**：对手把两张彩票各卖给你一份。你一共付出了 $q_E + q_{\neg E}$ 元；但明天无论 $E$ 发生还是不发生，两张彩票里恰好只有一张中奖，你必定只能收回 1 元。你的净收益恒为：

  $$
  1 - (q_E + q_{\neg E}) < 0
  $$

  - **情况二（报价之和小于 1，$q_E + q_{\neg E} < 1$）**：对手反过来从你手里各买走一份。你一共只收到 $q_E + q_{\neg E}$ 元，但明天无论哪种情况发生，你都必须兑付 1 元。你的净收益恒为：

  $$
  (q_E + q_{\neg E}) - 1 < 0
  $$

  这种“无论世界最终发生什么，都必然亏钱”的组合，就叫作**荷兰赌（Dutch Book）**。它把抽象的概率公理直接钉进了现实世界的博弈与利害之中：遵守概率一致性，是在现实世界里避免自我拆台的最低理性条件。
prose_en: |
  Why must subjective credences obey the axioms of probability instead of arbitrary numbers? Frank Ramsey and Bruno de Finetti anchored credence directly in real-world betting behavior.

  Suppose you treat $q_E$ as the fair price of a 1-unit ticket paying if $E$ occurs, and $q_{\neg E}$ for a ticket paying if $\neg E$ occurs:
  - If $q_E + q_{\neg E} > 1$, an adversary sells you one of each ticket; no matter what happens, you collect 1 unit and strictly lose $(q_E + q_{\neg E}) - 1$.
  - If $q_E + q_{\neg E} < 1$, the adversary buys one of each from you; no matter what happens, you pay out 1 unit and strictly lose $1 - (q_E + q_{\neg E})$.

  Violating probability additivity exposes an agent to a guaranteed loss across every possible world state—a **Dutch Book**.
formal_zh: 对任意正缩放单位 `D > 0` 与主观报价 `qE, qNotE : Int`，只要违背概率可加性（`qE + qNotE ≠ D`），必存在下注组合 `(sE, sNotE)` 使得事件发生时净收益 `netPayoffIfE < 0` 且事件不发生时净收益 `netPayoffIfNotE < 0`。
formal_en: For any scale `D > 0` and prices `qE, qNotE : Int`, if `qE + qNotE ≠ D`, there exist stakes `sE, sNotE : Int` yielding strictly negative net payoff in both outcomes.
@end
-/
theorem dutch_book_theorem (D qE qNotE : Int) (hViolation : qE + qNotE ≠ D) :
    ∃ sE sNotE : Int,
      netPayoffIfE D qE qNotE sE sNotE < 0 ∧
      netPayoffIfNotE D qE qNotE sE sNotE < 0 := by
  by_cases hgt : qE + qNotE > D
  · -- Overpriced: adversary sells 1 ticket of E and 1 ticket of ¬E to the agent
    refine ⟨1, 1, ?_, ?_⟩ <;> dsimp [netPayoffIfE, netPayoffIfNotE] <;> omega
  · -- Underpriced: adversary buys 1 ticket of E and 1 ticket of ¬E from the agent
    refine ⟨-1, -1, ?_, ?_⟩ <;> dsimp [netPayoffIfE, netPayoffIfNotE] <;> omega

/-! ### 1.12 Soft Bayesian Updating & Base Rate Fallacy -/

/--
  Soft Bayesian updating with noisy likelihood weights `lik : W → Nat`.
  Rather than hard zeroing, each state's prior weight is multiplied by the likelihood
  of observing the signal in that state.
-/
def softUpdate {W : Type u} (C : CredenceSpace W) (lik : W → Nat) : CredenceSpace W where
  states := C.states
  weight := fun w => C.weight w * lik w

/-- Medical diagnosis state space: either truly sick or healthy. -/
inductive HealthState where
  | sick
  | healthy
  deriving DecidableEq

/-- Rare disease prior: 1 in 1000 people has the disease (weights: sick = 1, healthy = 999). -/
def rareDiseasePrior : CredenceSpace HealthState where
  states := [.sick, .healthy]
  weight
    | .sick    => 1
    | .healthy => 999

/-- Noisy test with 99% accuracy: 99% true positive if sick, 1% false positive if healthy. -/
def positiveTestLikelihood : HealthState → Nat
  | .sick    => 99
  | .healthy => 1

def isSick : HealthState → Bool
  | .sick    => true
  | .healthy => false

/-
@entry
id: 1.12
kind: theorem
volume: I
chapter: ch1_2
lean_name: Ethica.Epistemology.base_rate_fallacy_diagnosis
depends: [1.7, 1.11]
title_zh: 带噪声的证据与基础比率谬误：为什么 99% 准确的体检阳性，患病概率仍不到 10%？
title_en: Noisy Signals and the Base Rate Fallacy: Why a 99% Accurate Positive Test Can Still Mean Under 10% Risk
thesis_zh: 一旦放松“观测绝不出错”的假设，引入带假阳性的软贝叶斯更新，就会得出一条极反直觉的统计定律：在极罕见事件中，即使检测准确率高达 99%，单次阳性结果背后的真实患病概率仍然可能低于 10%。
thesis_en: Once noisy observations replace error-free signals via soft Bayesian likelihood updating, a striking statistical phenomenon emerges: for a 1-in-1000 rare condition, even a 99% accurate positive test still leaves the true probability of illness below 10%.
prose_zh: |
  第一章的证据更新有一个很强的理想假设：只要看到信号，就把所有不符合的状态干脆清零。但现实世界里的信号几乎全都带着噪声——体检有假阳性，雷达有误报，目击者会看花眼。

  放宽这一假设，把每个状态的先验权重乘以该状态下观测到信号的**似然概率** $P(\text{信号} \mid w)$，就得到一般形式的**软贝叶斯更新**。

  看看它立刻揭示的一个著名现实陷阱（医学诊断与司法统计里的**基础比率谬误**）：
  假设一种罕见病在人群中的真实患病率是千分之一（ $P(\text{患病}) = 1/1000$， $P(\text{健康}) = 999/1000$ ）。现在有一项准确率高达 99% 的检测：
  - 如果确实患病，测出阳性的概率是 $99\%$ ；
  - 如果其实健康，误报假阳性的概率只有 $1\%$ 。

  某人随机体检测出阳性，他真正患病的概率有多大？大多数人的直觉会脱口而出“99%”。但代入软贝叶斯公式一算：

  $$
  P(\text{患病} \mid \text{阳性}) = \frac{1 \times 99}{1 \times 99 + 999 \times 1} = \frac{99}{1098} \approx 9.02\% < 10\%
  $$

  为什么反差如此惊人？因为健康人群的基数比患病人群大将近一千倍——健康人里哪怕只有 1% 误报，产生的假阳性人数（999 份）依然是真阳性人数（99 份）的十倍以上！

  这一结果提醒我们：面对现实世界中带噪声的证据，**绝不能只盯着信号本身的准确率，而忽略背景先验（基础比率）**。
prose_en: |
  Real-world signals carry noise: medical tests produce false positives, sensors misfire, and witnesses err. Relaxing hard conditioning into soft likelihood multiplication yields the general Bayes update—and immediately exposes the **Base Rate Fallacy**.

  Suppose a rare disease affects 1 in 1,000 people, and a test has 99% sensitivity and a 1% false-positive rate. Even after testing positive:

  $$
  P(\text{sick} \mid +) = \frac{1 \times 99}{1 \times 99 + 999 \times 1} = \frac{99}{1098} \approx 9.02\% < 10\%
  $$

  Because healthy people vastly outnumber sick ones, even a 1% false-positive rate produces ten times more false alarms than true positives. Judging noisy evidence without its base rate systematically misleads intuition.
formal_zh: 定义软似然更新算子 `softUpdate`；在千分之一患病率与 99% 准确率（1% 假阳性）模型 `rareDiseasePrior` 上，以精确整数算术证出后验权重满足 `eventWeight post isSick * 10 < totalWeight post`（即真实患病后验概率严格低于 10%）。
formal_en: Defines `softUpdate`; on `rareDiseasePrior` (1/1000 base rate, 99% sensitivity, 1% false positive), proves `eventWeight (softUpdate rareDiseasePrior positiveTestLikelihood) isSick * 10 < totalWeight (softUpdate rareDiseasePrior positiveTestLikelihood)`.
@end
-/
theorem base_rate_fallacy_diagnosis :
    let post := softUpdate rareDiseasePrior positiveTestLikelihood
    eventWeight post isSick * 10 < totalWeight post := by
  decide

/-! ### 1.13 Value of Information (I. J. Good, 1967) -/

/-- Weighted expected utility (unnormalized by `totalWeight`) of choosing action `a` in space `C`. -/
def weightedUtility {W Act : Type u} (C : CredenceSpace W) (u : Act → W → Int) (a : Act) : Int :=
  C.states.foldl (fun acc w => acc + (C.weight w : Int) * u a w) 0

private theorem foldl_int_add {W : Type u} (xs : List W) (f g : W → Int) (a b : Int) :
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

/-- Law of total expectation for a binary partition `H` vs `¬H`. -/
theorem weightedUtility_split {W Act : Type u} (C : CredenceSpace W)
    (u : Act → W → Int) (H : W → Bool) (a : Act) :
    weightedUtility (conditionOn C H) u a +
    weightedUtility (conditionOn C (fun w => !H w)) u a =
    weightedUtility C u a := by
  unfold weightedUtility conditionOn
  rw [foldl_int_add]
  have hfn : (fun acc w => acc + ((↑(if H w = true then C.weight w else 0) : Int) * u a w +
                                  (↑(if (!H w) = true then C.weight w else 0) : Int) * u a w))
           = (fun acc w => acc + (C.weight w : Int) * u a w) := by
    funext acc w
    by_cases h : H w = true <;> simp [h]
  rw [hfn]
  rfl

/-
@entry
id: 1.13
kind: theorem
volume: I
chapter: ch1_2
lean_name: Ethica.Epistemology.value_of_free_information_nonneg
depends: [1.7, 1.11]
title_zh: 信息价值定理（I. J. Good）：为什么免费信息永远不会拉低理性决策的期望收益？
title_en: Good's Value of Information Theorem: Free Information Never Hurts Expected Utility
thesis_zh: 在期望效用决策模型中，先查看一条免费信号再分别选择各自的最优行动，其总期望收益永远大于等于不看信号直接拍板的收益——而一旦查证存在成本 $c$，只有当信息的期望增量超过 $c$ 时，才值得继续查证。
thesis_en: Conditioning one's action on a free signal always yields expected utility at least as high as acting blind—defining the exact Value of Information that governs whether costly inquiry is worth paying for.
prose_zh: |
  在现实世界里，认知的终点不只是“得出一个概率”，而是要**采取行动、承担结果**，而且收集信息往往需要花费时间与金钱。

  统计学家古德（I. J. Good, 1967）用期望效用框架接通了认识论与决策经济学。假设你面对一组可选行动，每种行动在不同状态下有不同的收益 $u(a, w)$。现在有一项免费检测可以告诉你信号 $H$ 是否发生：
  - **不看信号直接拍板**：你只能选定同一个行动 $a^*$ 应对所有情况，期望收益为 $\mathbb{E}[u(a^*)]$；
  - **先看信号再分别择优**：如果看到 $H$，你选在 $H$ 下最好的行动 $a_1$；如果看到 $\neg H$，你选在 $\neg H$ 下最好的行动 $a_2$。

  根据全期望公式，对任意固定行动 $a^*$，其总期望都可以拆成 $H$ 与 $\neg H$ 两部分之和：

  $$
  \mathbb{E}[u(a^*)] = \mathbb{E}[u(a^*) \cdot \mathbf{1}_H] + \mathbb{E}[u(a^*) \cdot \mathbf{1}_{\neg H}] \le \max_{a_1} \mathbb{E}[u(a_1) \cdot \mathbf{1}_H] + \max_{a_2} \mathbb{E}[u(a_2) \cdot \mathbf{1}_{\neg H}]
  $$

  两边之差，就是经济学与决策科学里极其核心的概念——**信息价值（Value of Information, VOI）**：
  1. 免费信息的价值永远大于等于 $0$；
  2. 信息之所以有正价值，**当且仅当它有可能改变你的行动**（如果无论检测结果如何你都打算做同一件事，那么这条信息在决策上价值为 $0$）；
  3. 一旦现实中获取信息需要付出成本 $c$，理性决策的精确边界就清晰了：只有当 $\text{VOI} > c$ 时才应该继续调查，否则就应当在不确定下直接决策。
prose_en: |
  In real life, beliefs guide actions, and gathering evidence costs time and money. I. J. Good (1967) linked Bayesian epistemology directly to decision theory.

  Compare choosing one fixed action $a^*$ blindly against observing a binary signal $H$ first and picking optimal actions $a_1$ (if $H$) and $a_2$ (if $\neg H$). By total expectation, every fixed action decomposes across $H$ and $\neg H$, so tailoring your action after seeing the signal always achieves expected utility at least as large as any blind choice. The gap defines the **Value of Information (VOI)**: always non-negative, strictly positive only when the signal can change your action, and worth paying for whenever $\text{VOI} > c$.
formal_zh: 对任意权重空间 `C`、收益函数 `u`、二元信号 `H`，以及分别在 `H` 与 `¬H` 条件空间上取得最优收益的行动 `aH, aNotH`，证明对任意盲选行动 `aBlind` 恒有 `weightedUtility C u aBlind ≤ weightedUtility (conditionOn C H) u aH + weightedUtility (conditionOn C ¬H) u aNotH`。
formal_en: Proves that for any blind action `aBlind` and signal-optimal actions `aH`, `aNotH`, `weightedUtility C u aBlind ≤ weightedUtility (conditionOn C H) u aH + weightedUtility (conditionOn C ¬H) u aNotH`.
@end
-/
theorem value_of_free_information_nonneg {W Act : Type u}
    (C : CredenceSpace W) (u : Act → W → Int) (H : W → Bool)
    (aBlind aH aNotH : Act)
    (hOptH    : weightedUtility (conditionOn C H) u aBlind ≤ weightedUtility (conditionOn C H) u aH)
    (hOptNotH : weightedUtility (conditionOn C (fun w => !H w)) u aBlind ≤
                weightedUtility (conditionOn C (fun w => !H w)) u aNotH) :
    weightedUtility C u aBlind ≤
    weightedUtility (conditionOn C H) u aH +
    weightedUtility (conditionOn C (fun w => !H w)) u aNotH := by
  rw [← weightedUtility_split C u H aBlind]
  omega

end Ethica.Epistemology
