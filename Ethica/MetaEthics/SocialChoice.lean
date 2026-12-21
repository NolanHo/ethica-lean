/-
  Ethica.MetaEthics.SocialChoice
  ===============================
  Volume II, Chapter 3: From Meta-Ethics to Social Choice Theory & Institutional Economics.

  Moves from evaluating single-agent rankings to aggregating diverse individual preferences
  into collective social choices, incorporating two foundational impossibility results:
    2.10 Condorcet's Voting Paradox (1785) — individual transitivity fails to preserve collective transitivity
    2.11 Sen's Impossibility of a Paretian Liberal (Amartya Sen, 1970 — Nobel Prize in Economics)
-/

import Ethica.Core.Audit
import Ethica.MetaEthics.Structure
import Ethica.MetaEthics.Systems

namespace Ethica.MetaEthics

open Ethica.Core

/-! ### 2.10 Condorcet's Voting Paradox (1785) -/

inductive Candidate where
  | A | B | C
  deriving DecidableEq

/-- Rank score (higher = preferred) for each of three rational voters. -/
def voter1Rank : Candidate → Nat | .A => 3 | .B => 2 | .C => 1
def voter2Rank : Candidate → Nat | .B => 3 | .C => 2 | .A => 1
def voter3Rank : Candidate → Nat | .C => 3 | .A => 2 | .B => 1

def prefers (rank : Candidate → Nat) (x y : Candidate) : Bool :=
  decide (rank y < rank x)

/-- Majority vote among the 3 voters: `x` beats `y` iff at least 2 of 3 voters strictly prefer `x`. -/
def majorityBeats (x y : Candidate) : Prop :=
  let v1 := if prefers voter1Rank x y then 1 else 0
  let v2 := if prefers voter2Rank x y then 1 else 0
  let v3 := if prefers voter3Rank x y then 1 else 0
  v1 + v2 + v3 ≥ 2

/-
@entry
id: 2.10
kind: tension
volume: II
chapter: ch2_3
lean_name: Ethica.MetaEthics.condorcet_voting_paradox
depends: [2.2, 2.9]
title_zh: 孔多塞投票悖论（社会选择理论）：为什么理性个体的多数决会产生循环？
title_en: Condorcet's Voting Paradox: Why Rational Voters Produce Collective Majority Cycles
thesis_zh: 即使每一位选民的个人偏好都严格满足一致性与传递性，使用简单多数决把三人的偏好聚合成群体选择时，仍可能产生 A 胜 B、B 胜 C、C 又胜 A 的死循环。
thesis_en: Even when every individual voter holds a perfectly consistent, transitive preference ranking, simple majority voting can aggregate them into a collective cycle: A beats B, B beats C, and C beats A.
prose_zh: |
  前面两章讨论的是单套评价排序的内部结构；一旦走进现实多人社会，核心问题立刻变成：**当每个公民各有自己合理且自洽的偏好排序，怎样把它们汇总成一个“集体决定”？**

  1785 年，法国数学家兼哲学家孔多塞发现了社会选择理论的第一个惊人裂缝。假设三位完全理性的选民对三个方案 $A, B, C$ 有如下严格传递的排序：
  - 选民 1：$A > B > C$
  - 选民 2：$B > C > A$
  - 选民 3：$C > A > B$

  如果采用最符合直觉的民主规则——两两对比、少数服从多数：
  - $A$ 对 $B$：选民 1 和 3 支持 $A$（2 票对 1 票），集体判定 **$A$ 胜 $B$**；
  - $B$ 对 $C$：选民 1 和 2 支持 $B$（2 票对 1 票），集体判定 **$B$ 胜 $C$**；
  - $C$ 对 $A$：选民 2 和 3 支持 $C$（2 票对 1 票），集体判定 **$C$ 胜 $A$**！

  每个选民个体都完全理性、绝不循环，可多数决聚合出的集体意志竟然成了 $A > B > C > A$ 的闭环，直接违背传递性！这也是二十世纪肯尼斯·阿罗（Kenneth Arrow）证明**阿罗不可能定理**的直接起点：不存在任何完美的投票规则，能同时满足非独裁、帕累托效率、无关选项独立与集体传递性——正因如此，现实民主制度中的议程设置权（谁先和谁投票）才拥有如此巨大的隐性权力。
prose_en: |
  Moving from a single evaluative standard to a multi-person society raises the central question of Social Choice Theory: how do we aggregate consistent individual rankings into one collective ranking?

  Marquis de Condorcet (1785) showed that even when three voters each hold strictly transitive rankings ($A > B > C$, $B > C > A$, and $C > A > B$), pairwise majority voting produces a cycle: $A$ beats $B$ (2–1), $B$ beats $C$ (2–1), and $C$ beats $A$ (2–1). Individual rationality does not guarantee collective transitivity—opening the path to Arrow's Impossibility Theorem and explaining why agenda-setting power matters so deeply in real institutions.
formal_zh: 在三选民三候选人模型中，证明每位选民的偏好均严格传递，而多数决社会排序 `majorityBeats` 同时满足 `majorityBeats A B ∧ majorityBeats B C ∧ majorityBeats C A`，从而严格违背传递性（`¬ IsOrderTransitive majorityBeats`）。
formal_en: Proves that while each voter holds a transitive ranking, pairwise `majorityBeats` produces the cycle `A > B > C > A`, directly refuting `IsOrderTransitive majorityBeats`.
@end
-/
theorem condorcet_voting_paradox :
    majorityBeats .A .B ∧
    majorityBeats .B .C ∧
    majorityBeats .C .A ∧
    ¬ IsOrderTransitive majorityBeats := by
  have hAB : majorityBeats .A .B := by unfold majorityBeats; decide
  have hBC : majorityBeats .B .C := by unfold majorityBeats; decide
  have hCA : majorityBeats .C .A := by unfold majorityBeats; decide
  have hNotAC : ¬ majorityBeats .A .C := by unfold majorityBeats; decide
  refine ⟨hAB, hBC, hCA, ?_⟩
  intro hTrans
  exact hNotAC (hTrans .A .B .C hAB hBC)

/-! ### 2.11 Sen's Impossibility of a Paretian Liberal (Amartya Sen, 1970) -/

/--
  Sen's famous 3-state reading scenario (*The Impossibility of a Paretian Liberal*, 1970):
  - `none`   : neither person reads the book
  - `aReads` : person A (Prude) reads the book
  - `bReads` : person B (Lewd) reads the book
-/
inductive BookState where
  | none
  | aReads
  | bReads
  deriving DecidableEq

/-- Prude (A) prefers: none > aReads > bReads. -/
def prudeRank : BookState → Nat
  | .none   => 3
  | .aReads => 2
  | .bReads => 1

/-- Lewd (B) prefers: aReads > bReads > none. -/
def lewdRank : BookState → Nat
  | .aReads => 3
  | .bReads => 2
  | .none   => 1

/--
  A social preference relation `SocialBetter` satisfies:
  1. Weak Pareto: if BOTH individuals strictly prefer `x` over `y`, society ranks `x` over `y`.
  2. Minimal Liberty: A decides between `none` and `aReads` (whether A reads),
     and B decides between `bReads` and `none` (whether B reads).
  3. Acyclicity (Best-Element Existence): there exists at least one socially undefeated state `best`.
-/
def SatisfiesWeakPareto (SocialBetter : BookState → BookState → Prop) : Prop :=
  ∀ x y, prudeRank y < prudeRank x → lewdRank y < lewdRank x → SocialBetter x y

def SatisfiesMinimalLiberty (SocialBetter : BookState → BookState → Prop) : Prop :=
  -- A's private sphere (`none` vs `aReads`): A prefers `none`, so society ranks `none > aReads`
  SocialBetter .none .aReads ∧
  -- B's private sphere (`bReads` vs `none`): B prefers `bReads`, so society ranks `bReads > none`
  SocialBetter .bReads .none

def HasSociallyBestState (SocialBetter : BookState → BookState → Prop) : Prop :=
  ∃ best : BookState, ∀ other : BookState, ¬ SocialBetter other best

/-
@entry
id: 2.11
kind: tension
volume: II
chapter: ch2_3
lean_name: Ethica.MetaEthics.sen_paretian_liberal_impossibility
depends: [2.2, 2.10]
title_zh: 森的自由主义悖论（福利经济学）：为什么“全体一致同意”与“最小个人自由”无法共存？
title_en: Sen's Impossibility of a Paretian Liberal: Why Unanimity Collides With Minimal Liberty
thesis_zh: 诺贝尔经济学奖得主阿马蒂亚·森证明：只要社会选择同时尊重“全体一致同意（弱帕累托）”和“每人至少有一件私事自己做主（最小自由）”，就会存在某些偏好分布，使得社会根本找不到任何一个不被打败的最优方案。
thesis_en: Amartya Sen (1970) proved that no social choice rule can simultaneously guarantee a best undefeated outcome, respect unanimous preferences (Weak Pareto), and grant each of two people decision power over even one purely personal choice (Minimal Liberty).
prose_zh: |
  1970 年，阿马蒂亚·森（Amartya Sen，1998 年诺贝尔经济学奖得主）用一页多纸，证出了现代政治哲学与福利经济学中最具冲击力的定理之一——**帕累托自由主义的不可能性**。

  它不需要复杂的多数投票，只用到两条看起来弱到极致、几乎人人都愿意同时接受的原则：
  1. **弱帕累托原则（一致同意）**：如果社会里的**每一个人**都认为方案 $x$ 比 $y$ 好，社会就应该认为 $x$ 比 $y$ 好；
  2. **最小自由原则**：社会里的每个人，至少在**仅仅涉及自己的一件私事**上拥有决定权。

  森构造了一个只有两个人和一本书的绝妙故事：社会里有一本争议小说，有三个可能状态——**都不读**、**保守派甲读**、**自由派乙读**。
  - 保守派甲的偏好：**都不读 $>$ 甲读 $>$ 乙读**（最好没人读；如果非得有人读，宁可自己硬着头皮读，也不想让本就爱胡思乱想的乙读）；
  - 自由派乙的偏好：**甲读 $>$ 乙读 $>$ 都不读**（最想看到古板的甲去读这本书开开眼；其次是自己读；最差是没人读）。

  现在把两条温和原则同时打开，看看会发生什么：
  - 按**最小自由**，甲有权决定自己读不读，于是社会必须判定：**都不读 $>$ 甲读**；
  - 按**最小自由**，乙有权决定自己读不读，于是社会必须判定：**乙读 $>$ 都不读**；
  - 按**弱帕累托**，你会惊奇地发现甲和乙在“甲读 vs 乙读”上竟然**完全一致**（两人都认为甲读比乙读好！），于是社会必须判定：**甲读 $>$ 乙读**。

  三条合在一起，瞬间锁成一个死环：**甲读 $>$ 乙读 $>$ 都不读 $>$ 甲读**——三个状态里，**每一个都被另一个严格打败**，社会根本选不出任何一个不被否决的方案！

  森的定理深刻揭示了自由主义与福利经济学的底层裂痕：**哪怕只是最微弱的个人自由权利，与最温和的帕累托效率（全体一致同意）之间，也存在无法在逻辑上彻底消解的张力。** 现实社会必须在二者之间做出明确的制度权衡——这也与第二卷前面展示的“后果效率 vs 权利约束”的元伦理分叉遥相呼应。
prose_en: |
  Amartya Sen (1970, Nobel laureate in Economics) proved one of the sharpest impossibility results in political philosophy and welfare economics.

  Take two seemingly irresistible principles: **Weak Pareto** (if everyone strictly prefers $x$ to $y$, society ranks $x$ over $y$) and **Minimal Liberty** (each individual controls at least one purely private choice). Consider two people—Prude (A) and Lewd (B)—and one controversial book, with three states: `none`, `aReads`, `bReads`.
  - Prude prefers: `none > aReads > bReads`.
  - Lewd prefers: `aReads > bReads > none`.

  Minimal Liberty for A forces `none > aReads`; Minimal Liberty for B forces `bReads > none`; and Weak Pareto—since *both* A and B prefer `aReads` over `bReads`—forces `aReads > bReads`. Together they form a strict cycle where no undefeated social choice exists. Even minimal individual rights and unanimous welfare efficiency cannot always coexist without institutional trade-offs.
formal_zh: 证明在三状态读书模型 `BookState` 上，`SatisfiesWeakPareto SocialBetter`、`SatisfiesMinimalLiberty SocialBetter` 与 `HasSociallyBestState SocialBetter`（存在不被严格打败的社会最优状态）三者联合不一致，必然导出 `False`。
formal_en: Proves `JointlyInconsistent (SatisfiesWeakPareto S ∧ SatisfiesMinimalLiberty S ∧ HasSociallyBestState S)` on `BookState` for any social preference relation `S`.
@end
-/
theorem sen_paretian_liberal_impossibility (SocialBetter : BookState → BookState → Prop) :
    JointlyInconsistent
      (SatisfiesWeakPareto SocialBetter ∧
       SatisfiesMinimalLiberty SocialBetter ∧
       HasSociallyBestState SocialBetter) := by
  rintro ⟨hPareto, ⟨hNoneOverA, hBOverNone⟩, ⟨best, hBest⟩⟩
  have hAOverB : SocialBetter .aReads .bReads :=
    hPareto .aReads .bReads (by decide) (by decide)
  cases best with
  | none   => exact hBest .bReads hBOverNone
  | aReads => exact hBest .none hNoneOverA
  | bReads => exact hBest .aReads hAOverB

end Ethica.MetaEthics
