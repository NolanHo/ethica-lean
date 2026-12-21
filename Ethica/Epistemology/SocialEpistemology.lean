/-
  Ethica.Epistemology.SocialEpistemology
  =======================================
  Volume I, Chapter 3: From Epistemology to Game Theory & Social Epistemology.

  Relaxes the single-agent isolation assumption and brings in two landmark results
  from game theory and economics:
    1.14 Aumann's Agreement Theorem (Robert Aumann, 1976 — Nobel Prize in Economics)
    1.15 Information Cascades (Bikhchandani, Hirshleifer & Welch, 1992)
-/

import Ethica.Epistemology.Dialectics
import Ethica.Epistemology.DecisionTheory

namespace Ethica.Epistemology

/-! ### 1.14 Aumann's Agreement Theorem (1976) -/

/-- Sum of weights of a list of states (a partition cell). -/
def cellWeight {W : Type u} (weight : W → Nat) (cell : List W) : Nat :=
  cell.foldl (fun acc w => acc + weight w) 0

/-- Sum of weights of states in `cell` where event `E` holds. -/
def cellEventWeight {W : Type u} (weight : W → Nat) (E : W → Bool) (cell : List W) : Nat :=
  cell.foldl (fun acc w => acc + if E w then weight w else 0) 0

/-- Total weight across a list of disjoint partition cells. -/
def partitionTotalWeight {W : Type u} (weight : W → Nat) (cells : List (List W)) : Nat :=
  cells.foldl (fun acc c => acc + cellWeight weight c) 0

/-- Total event weight across a list of disjoint partition cells. -/
def partitionEventWeight {W : Type u} (weight : W → Nat) (E : W → Bool) (cells : List (List W)) : Nat :=
  cells.foldl (fun acc c => acc + cellEventWeight weight E c) 0

/--
  Core aggregation lemma for Aumann's Agreement Theorem:
  If every cell `c` in a partition has the SAME posterior ratio `num / den` for event `E`
  (i.e. `cellEventWeight c * den = num * cellWeight c`), then the union of all cells
  has that exact same ratio!
-/
private theorem partition_ratio_agg {W : Type u}
    (weight : W → Nat) (E : W → Bool) (num den : Nat)
    (cells : List (List W)) (accE accW : Nat)
    (hAcc : accE * den = num * accW)
    (hCells : ∀ c ∈ cells, cellEventWeight weight E c * den = num * cellWeight weight c) :
    cells.foldl (fun a c => a + cellEventWeight weight E c) accE * den =
    num * cells.foldl (fun a c => a + cellWeight weight c) accW := by
  induction cells generalizing accE accW with
  | nil => exact hAcc
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc := hCells c List.mem_cons_self
    have hNext : (accE + cellEventWeight weight E c) * den =
                 num * (accW + cellWeight weight c) := by
      rw [Nat.add_mul, Nat.mul_add, hAcc, hc]
    exact ih (accE + cellEventWeight weight E c) (accW + cellWeight weight c) hNext
      (fun x hx => hCells x (List.mem_cons_of_mem c hx))

/-
@entry
id: 1.14
kind: theorem
volume: I
chapter: ch1_3
lean_name: Ethica.Epistemology.aumann_agreement_theorem
depends: [1.5, 1.7]
title_zh: 奥曼一致性定理（博弈论）：拥有共同先验的理性人，不能“同意彼此保留分歧”
title_en: Aumann's Agreement Theorem: Rational Agents With a Common Prior Cannot Agree to Disagree
thesis_zh: 如果两个拥有相同先验概率的理性主体，各自掌握了不同的私有信息，但他们对同一事件的后验概率最终成为“公共知识”，那么这两个后验概率在数学上必然完全相等。
thesis_en: If two rational agents start from a common prior over states and their posteriors for an event E become Common Knowledge, then their posteriors must be strictly equal—even if they never share their raw private observations.
prose_zh: |
  1976 年，博弈论大师罗伯特·奥曼（Robert Aumann，2005 年诺贝尔经济学奖得主）发表了一篇只有四页、却震动了经济学与认识论的论文《同意存在分歧》（*Agreeing to Disagree*）。

  场景非常生活化：甲和乙对世界持有相同的初始先验概率，但各自观察了不同的私有线索，因此各自算出了对事件 $E$ 的后验概率 $q_A$ 与 $q_B$。现在他们只报出自己的概率数字（不交代背后的原始线索），经过反复确认，两人的后验概率 $q_A$ 与 $q_B$ 成为了**公共知识**（1.5 节）。你可能会想：既然信息不同，甲觉得 70%、乙觉得 30%，彼此心知肚明并“求同存异”，不是很正常吗？

  奥曼严格证明：**这在数学上是不可能的——必然有 $q_A = q_B$！**

  证明的直觉极其优雅：因为 $q_A$ 和 $q_B$ 是公共知识，从现实状态出发由两人信息划分共同连通出来的公共知识区域 $M$，既可以严丝合缝地切分成若干个甲的信息格子 $M = \bigsqcup A_i$，也可以严丝合缝地切分成若干个乙的信息格子 $M = \bigsqcup B_j$。
  - 在每一个甲的格子 $A_i$ 上，事件 $E$ 的条件概率都是常数 $q_A$，把所有 $A_i$ 加总，整个区域 $M$ 上事件 $E$ 的概率就必然等于 $q_A$；
  - 同理，在每一个乙的格子 $B_j$ 上，事件 $E$ 的条件概率都是常数 $q_B$，把所有 $B_j$ 加总，整个区域 $M$ 上事件 $E$ 的概率也必然等于 $q_B$。

  既然 $M$ 是同一个集合，于是立刻得出：

  $$
  q_A = P(E \mid M) = q_B
  $$

  这条定理的哲学穿透力极强：它像一台精准的诊断仪，指出了现实世界中一切持久分歧的真正来源——当两个聪明人充分沟通后依然意见相反，原因只可能是以下三条之一：**（1）他们没有共同先验；（2）其中至少一方没有按贝叶斯规则更新；（3）他们尚未就彼此的判断真正达成公共知识。**
prose_en: |
  In his landmark 1976 paper *Agreeing to Disagree*, Nobel laureate Robert Aumann proved a striking theorem of game theory and social epistemology: if two Bayesian agents share a common prior and their posteriors $q_A$ and $q_B$ for an event $E$ become Common Knowledge, then necessarily $q_A = q_B$.

  The proof is a gem of partition arithmetic: the common-knowledge reachable component $M$ is simultaneously a disjoint union of Alice's information cells (each with posterior $q_A$) and a disjoint union of Bob's information cells (each with posterior $q_B$). Summing over each partition yields:

  $$
  q_A = P(E \mid M) = q_B
  $$

  Hence persistent disagreement between rational people must trace back to differing priors, non-Bayesian updating, or lack of common knowledge.
formal_zh: 设公共知识连通分量 `M` 同时被划分为甲的等价类列表 `partA` 与乙的等价类列表 `partB`（二者覆盖同一总权重 `W(M) > 0` 与同一事件权重 `W(E ∩ M)`）。若甲在 `partA` 每个格子上的后验比均为 `numA / denA`、乙在 `partB` 每个格子上的后验比均为 `numB / denB`，则交叉相乘严格相等：`numA * denB = numB * denA`（即 $q_A = q_B$）。
formal_en: Given two partitions `partA`, `partB` of a common-knowledge component with positive total weight, if every cell of `partA` has ratio `numA / denA` and every cell of `partB` has ratio `numB / denB`, then `numA * denB = numB * denA`.
@end
-/
theorem aumann_agreement_theorem {W : Type u}
    (weight : W → Nat) (E : W → Bool)
    (partA partB : List (List W))
    (numA denA numB denB : Nat)
    (hSameTotal : partitionTotalWeight weight partA = partitionTotalWeight weight partB)
    (hSameEvent : partitionEventWeight weight E partA = partitionEventWeight weight E partB)
    (hPosTotal  : partitionTotalWeight weight partA > 0)
    (hConstA    : ∀ c ∈ partA, cellEventWeight weight E c * denA = numA * cellWeight weight c)
    (hConstB    : ∀ c ∈ partB, cellEventWeight weight E c * denB = numB * cellWeight weight c) :
    numA * denB = numB * denA := by
  have hA : partitionEventWeight weight E partA * denA = numA * partitionTotalWeight weight partA :=
    partition_ratio_agg weight E numA denA partA 0 0 (by simp) hConstA
  have hB : partitionEventWeight weight E partB * denB = numB * partitionTotalWeight weight partB :=
    partition_ratio_agg weight E numB denB partB 0 0 (by simp) hConstB
  rw [← hSameEvent, ← hSameTotal] at hB
  let WE := partitionEventWeight weight E partA
  let WM := partitionTotalWeight weight partA
  have h1 : (numA * denB) * WM = WE * denA * denB := by
    calc (numA * denB) * WM
        = (numA * WM) * denB := by rw [Nat.mul_right_comm]
      _ = (WE * denA) * denB := by rw [← hA]
  have h2 : (numB * denA) * WM = WE * denA * denB := by
    calc (numB * denA) * WM
        = (numB * WM) * denA := by rw [Nat.mul_right_comm]
      _ = (WE * denB) * denA := by rw [← hB]
      _ = WE * denA * denB   := by rw [Nat.mul_right_comm]
  have hEq : (numA * denB) * WM = (numB * denA) * WM := h1.trans h2.symm
  exact Nat.eq_of_mul_eq_mul_right hPosTotal hEq

/-! ### 1.15 Information Cascades (Bikhchandani, Hirshleifer & Welch, 1992) -/

/-- Binary true state of a project/choice: genuinely good or genuinely bad. -/
inductive ProjectQuality where
  | good
  | bad
  deriving DecidableEq

/-- Symmetric 1:1 prior over `good` and `bad`. -/
def bhwPrior : CredenceSpace ProjectQuality where
  states := [.good, .bad]
  weight
    | .good => 1
    | .bad  => 1

/-- Private noisy signal with 2/3 accuracy: High signal has likelihood (2 if good, 1 if bad). -/
def signalHighLik : ProjectQuality → Nat
  | .good => 2
  | .bad  => 1

/-- Low signal has symmetric likelihood (1 if good, 2 if bad). -/
def signalLowLik : ProjectQuality → Nat
  | .good => 1
  | .bad  => 2

def isGoodProject : ProjectQuality → Bool
  | .good => true
  | .bad  => false

def isBadProject : ProjectQuality → Bool
  | .good => false
  | .bad  => true

/--
  Agent 3's posterior after observing two prior rational `Adopt` decisions (revealing two High signals)
  and then receiving their OWN private signal (either High or Low).
-/
def afterTwoHighs : CredenceSpace ProjectQuality :=
  softUpdate (softUpdate bhwPrior signalHighLik) signalHighLik

/-
@entry
id: 1.15
kind: theorem
volume: I
chapter: ch1_3
lean_name: Ethica.Epistemology.information_cascade_overrides_private_signal
depends: [1.12, 1.14]
title_zh: 信息瀑布（行为经济学）：为什么每个人都完全理性，群体却可能集体犯错？
title_en: Information Cascades: Why Completely Rational Individuals Can Herd Into Collective Error
thesis_zh: 在依次观察他人行动与各自私有噪声信号的博弈模型中，只要前两个人碰巧收到错误信号并选择采纳，第三个人即使亲眼收到反面的真实信号，按贝叶斯公式算出的最优决策依然是忽略自己的信号、跟随人群。
thesis_en: In a sequential Bayesian herding model, once the first two agents happen to receive noisy positive signals and adopt, the third agent rationally ignores even a contradictory private signal—trapping all subsequent rational agents in a cascade.
prose_zh: |
  奥曼定理讲的是理想沟通后的共识；但在真实社会里，人们往往**看不见别人手里的原始证据，只能看见别人的行动**（比如餐厅门口排长队、股市里别人在买入、热门商品的销量）。

  1992 年，经济学家比克钱达尼、赫什莱弗与韦尔奇（Bikhchandani, Hirshleifer & Welch）揭示了著名的**信息瀑布（Information Cascade）**现象。设想一个项目事前好坏各占 50%，每个人都能独立获得一份准确率为 $2/3$ 的私有信号（看涨或看跌）：
  1. 第 1 个人恰好撞上噪声，拿到“看涨”信号，按贝叶斯更新后好坏比为 $2 : 1$，于是理性选择**跟进**；
  2. 第 2 个人也恰好撞上噪声，拿到“看涨”信号，结合第 1 个人的行动，好坏比升到 $4 : 1$，同样理性选择**跟进**；
  3. 轮到第 3 个人——**哪怕他自己亲手拿到了真实的“看跌”信号**，他根据前两人的行动推断出两个“看涨”，再结合自己的一个“看跌”，严格代入软贝叶斯公式：

  $$
  \frac{P(\text{好} \mid \text{涨}, \text{涨}, \text{跌})}{P(\text{坏} \mid \text{涨}, \text{涨}, \text{跌})} = \frac{(2/3)^2 \cdot (1/3)}{(1/3)^2 \cdot (2/3)} = \frac{2}{1} > 1
  $$

  结果令人震惊：无论第 3 个人自己拿到的是“看涨”还是“看跌”，**他理性计算出的最优决定都是“跟进”**！这意味着从第 3 个人开始，他的公开行动彻底不再反映他的私有信息。第 4、第 5、直到第 100 个人都面临完全相同的处境——哪怕后面九十八个人手里全都是真实的“看跌”信号，群体依然会锁死在错误的集体狂热里。

  信息瀑布以极冷峻的数学说明：**个体理性并不自动保证群体智慧**。要想打破从众盲区，制度上必须鼓励公开原始私有信号（而不只是展示投票结果或排队人数）。
prose_en: |
  In real societies we rarely see others' raw evidence—we only observe their choices (crowded restaurants, stock inflows, viral trends).

  Bikhchandani, Hirshleifer, and Welch (1992) modeled rational agents with 2/3-accurate private signals choosing sequentially. If the first two agents happen to receive noisy High signals and adopt, Agent 3 faces two inferred High signals plus their own signal. Even when Agent 3 privately receives a Low signal:

  $$
  \frac{P(\text{good} \mid H, H, L)}{P(\text{bad} \mid H, H, L)} = \frac{(2/3)^2 (1/3)}{(1/3)^2 (2/3)} = \frac{2}{1} > 1
  $$

  Thus Agent 3 rationally chooses Adopt *regardless* of their private signal—cutting off all new information flow to the public and locking arbitrarily many subsequent rational agents into a mistaken herd.
formal_zh: 在 BHW 标准模型（先验 1:1，信号准确率 2/3）中，证出当第 3 个主体观察到前两个 `High` 行动后，无论其自身私有信号为 `signalHighLik` 还是 `signalLowLik`，软贝叶斯更新后 `isGoodProject` 的后验权重均严格大于 `isBadProject`（理性最优行动与私有信号无关）。
formal_en: In the canonical BHW model (1:1 prior, 2/3 signal accuracy), proves that after two observed High actions, Agent 3's posterior strictly favors `good` over `bad` whether their private signal is High or Low.
@end
-/
theorem information_cascade_overrides_private_signal :
    let postIfHigh := softUpdate afterTwoHighs signalHighLik
    let postIfLow  := softUpdate afterTwoHighs signalLowLik
    (eventWeight postIfHigh isGoodProject > eventWeight postIfHigh isBadProject) ∧
    (eventWeight postIfLow  isGoodProject > eventWeight postIfLow  isBadProject) := by
  decide

end Ethica.Epistemology
