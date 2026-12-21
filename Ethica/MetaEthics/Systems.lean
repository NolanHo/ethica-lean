/-
  Ethica.MetaEthics.Systems
  ==========================
  Volume II (Part 3): Classification of Consistent Ethical System Families.

  After ruling out inconsistent axiom combinations in `Exclusions.lean`, we prove
  the consistency of THREE distinct normative system families—each corresponding to
  a different choice of meta-ethical axiom switches, and each proved alongside its
  exact logical trade-off:

    2.7 System M-I  : Consequentialist / Additive Welfare Family
                      (Consistent + Total Comparability + Unbounded Substitutability;
                       Trade-off: must accept Repugnant Conclusion & minority trade-offs)

    2.8 System M-II : Threshold / Lexicographic Constraint Family (Rights & Dignity)
                      (Consistent + Protects Dignity Floor + Blocks Repugnant Conclusion;
                       Trade-off: must abandon continuous substitutability across thresholds)

    2.9 System M-III: Value Pluralism / Partial-Order Family
                      (Consistent + Multi-dimensional Pareto monotonicity;
                       Trade-off: must abandon Total Comparability — genuine tragic ties exist)
-/

import Ethica.Core.Audit
import Ethica.MetaEthics.Structure
import Ethica.MetaEthics.Exclusions

namespace Ethica.MetaEthics

open Ethica.Core
open Ethica.Ethics

/-! ### Family M-I: Consequentialist / Additive Aggregation Systems -/

/-- Equivalence of populations under total welfare. -/
def EqualTotal (P Q : PosPopulation) : Prop :=
  totalWelfare P = totalWelfare Q

/-
@entry
id: 2.7
kind: theorem
volume: II
lean_name: Ethica.MetaEthics.system_consequentialist_consistent
depends: [2.2, 2.4]
title_zh: 相容系统 M-I：后果主义与总量聚合家族（及其必然代价）
title_en: Consistent System M-I: Consequentialist Aggregation (and Its Logical Cost)
thesis_zh: 如果选择保留“完备可比性”和“无限可替代性”（把所有人的福利统一折算加总），可以得到一套完全逻辑自洽的伦理系统——但它逻辑上必然要承担接受厌恶结论与允许牺牲少数人的代价。
thesis_en: Choosing total comparability and unbounded substitutability yields a fully consistent ethical system—at the provably unavoidable cost of accepting the Repugnant Conclusion and allowing minority sacrifice for large aggregate gains.
prose_zh: |
  在排除了“既要自由加总又要拒绝厌恶结论”的矛盾愿望后，第一条逻辑上站得住脚的出路，是坦然选择**后果主义 / 总量聚合家族**。

  这个系统用单一的福利总分来比较一切状态，我们在 Lean 里直接证明了它的相容性与全部结构特征：
  - **它保住了什么**：
    1. 规范一致（绝不会既判甲优于乙、又判乙优于甲）且满足传递性；
    2. **完备可比**：任意两个社会状态，总能明确比出谁好谁坏或完全等价，永远不会出现“无法比较”的僵局；
    3. 决策极其清晰，易于结合数学优化与预期效用计算。
  - **它必须付出的逻辑代价**：
    1. 必然接受**无限可替代性**（帕菲特厌恶结论不可避免）；
    2. 只要其余人的收益总和足够大，牺牲单个人的低谷处境在排序上会被判为“更优”。
prose_en: |
  Once the contradictory wish to combine free aggregation with quality barriers is ruled out, the first logically consistent branch is the **Consequentialist / Additive family**.

  Lean certifies that total-welfare ranking is consistent, transitive, and totally comparable—every pair of states can be cleanly ranked without deadlocks. Its provable logical cost is unbounded substitutability: it must accept Parfit's Repugnant Conclusion and allow large collective gains to outweigh severe harm to an individual.
formal_zh: 证明总功利排序 `BetterTotal` 构成一个相容系统，同时满足规范一致性、传递性与完备可比性（相对 `EqualTotal`），并必然满足无限可替代性 `AllowsUnboundedSubstitution BetterTotal`。
formal_en: Proves `BetterTotal` satisfies `IsNormativelyConsistent`, `IsOrderTransitive`, `HasTotalComparability BetterTotal EqualTotal`, and unavoidably `AllowsUnboundedSubstitution BetterTotal`.
@end
-/
theorem system_consequentialist_consistent :
    IsNormativelyConsistent BetterTotal ∧
    IsOrderTransitive BetterTotal ∧
    HasTotalComparability BetterTotal EqualTotal ∧
    AllowsUnboundedSubstitution BetterTotal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q h1 h2
    unfold BetterTotal at h1 h2
    omega
  · intro P Q R h1 h2
    unfold BetterTotal at h1 h2 ⊢
    omega
  · intro P Q
    unfold BetterTotal EqualTotal
    omega
  · intro A ε hε
    exact parfit_repugnant_conclusion A ε hε

/-! ### Family M-II: Lexicographic Constraint / Rights & Dignity Systems -/

/-- Explicit threshold parameters for a lexicographic constraint system. -/
structure ThresholdSpec where
  floor     : Nat
  flourish  : Nat
  floor_lt  : floor < flourish

/-- Lexicographic constraint ordering: (1) protect floor, (2) protect flourishing, (3) total welfare. -/
def BetterLex (S : ThresholdSpec) (P Q : PosPopulation) : Prop :=
  (AllAtLeast P S.floor ∧ HasMemberBelow Q S.floor) ∨
  (AllAtLeast P S.floor ∧ AllAtLeast Q S.floor ∧
   AllAtLeast P S.flourish ∧ AllBelow Q S.flourish) ∨
  (AllAtLeast P S.floor ∧ AllAtLeast Q S.floor ∧
   ¬ (AllAtLeast Q S.flourish ∧ AllBelow P S.flourish) ∧
   ¬ (AllAtLeast P S.flourish ∧ AllBelow Q S.flourish) ∧
   BetterTotal P Q)

/-
@entry
id: 2.8
kind: theorem
volume: II
lean_name: Ethica.MetaEthics.system_constraint_lexicographic_consistent
depends: [2.2, 2.4]
title_zh: 相容系统 M-II：权利约束与词典序家族（及其必然代价）
title_en: Consistent System M-II: Constraint & Lexicographic Systems (and Their Logical Cost)
thesis_zh: 如果选择关闭“无限可替代性”开关，把个体底线和生命繁荣设为优先于总量计算的词典式约束，同样可以得到一套完全相容的系统——其必然代价是放弃跨门槛的连续折算。
thesis_en: Turning off unbounded substitutability in favor of lexicographic thresholds for basic dignity and flourishing yields a second consistent ethical family—at the cost of giving up continuous trade-offs across thresholds.
prose_zh: |
  第二条逻辑上自洽的出路，是拒绝把一切价值都折算进同一个总分，转而采取**词典序约束家族**（涵盖了义务论权利边界、罗尔斯词典序优先与尊严伦理）。

  这套排序像查字典一样分三层比较：先看有没有人跌破基本尊严底线；都守住底线时，再看是否全员达到繁荣门槛；前两层不相上下时，再比较总福利。我们在 Lean 里证明了它的相容性与代价：
  - **它保住了什么**：
    1. 规范一致（不会自相矛盾）；
    2. 严格保护个体底线（无论总福利多高，压低少数人跌破底线的方案均劣于全员守住底线的方案）；
    3. 严格阻断帕菲特厌恶结论（再多勉强存活的人也无法压过繁荣群体）。
  - **它必须付出的逻辑代价**：
    1. 必须放弃**无限可替代性**（跨过门槛时存在陡峭的“词典式断崖”：哪怕一人略微跌破底线，其余一万人的巨大增量也无法补偿）；
    2. 必须在系统外部选定具体的底线与门槛标准。
prose_en: |
  The second consistent family switches off unbounded substitutability and adopts a **lexicographic constraint ordering** (encompassing rights-based, Rawlsian priority, and dignity frameworks): first check universal floor protection, second check flourishing quality, and third compare aggregate welfare.

  Lean certifies that this ordering is normatively consistent, protects every individual's floor, and blocks Parfit's Repugnant Conclusion. Its logical cost is abandoning continuous trade-offs: crossing a threshold creates a strict cliff that no amount of welfare elsewhere can compensate, and the threshold levels themselves must be specified outside pure logic.
formal_zh: 对任意满足 `floor < flourish` 的参数 `S : ThresholdSpec`，证明 `BetterLex S` 同时满足规范一致性、底线保护 `ProtectsDignityFloor` 与繁荣门槛保护 `ProtectsFlourishing`，并且必然不满足无限可替代性（`¬ AllowsUnboundedSubstitution (BetterLex S)`，当 `1 < S.flourish`）。
formal_en: Proves `BetterLex S` is `IsNormativelyConsistent`, satisfies `ProtectsDignityFloor` and `ProtectsFlourishing`, and necessarily rejects `AllowsUnboundedSubstitution` whenever `1 < S.flourish`.
@end
-/
theorem system_constraint_lexicographic_consistent (S : ThresholdSpec) (hF : 1 < S.flourish) :
    IsNormativelyConsistent (BetterLex S) ∧
    ProtectsDignityFloor (BetterLex S) S.floor ∧
    ProtectsFlourishing (BetterLex S) S.flourish ∧
    ¬ AllowsUnboundedSubstitution (BetterLex S) := by
  have hNoBoth : ∀ P, AllAtLeast P S.floor → HasMemberBelow P S.floor → False := by
    rintro P ⟨_, hge⟩ ⟨u, hu, hlt⟩
    have := hge u hu
    omega
  have hNoFlBoth : ∀ P, AllAtLeast P S.flourish → AllBelow P S.flourish → False := by
    rintro P ⟨hne, hge⟩ hlt
    cases P with
    | nil => exact hne rfl
    | cons x xs =>
      have h1 := hge x List.mem_cons_self
      have h2 := hlt x List.mem_cons_self
      omega
  have hCons : IsNormativelyConsistent (BetterLex S) := by
    intro P Q hPQ hQP
    rcases hPQ with ⟨hPf, hQb⟩ | ⟨hPf, hQf, hPfl, hQbl⟩ | ⟨hPf, hQf, hN1, hN2, hTotPQ⟩
    · rcases hQP with ⟨hQf, hPb⟩ | ⟨hQf, _, _, _⟩ | ⟨hQf, _, _, _, _⟩
      · exact hNoBoth Q hQf hQb
      · exact hNoBoth Q hQf hQb
      · exact hNoBoth Q hQf hQb
    · rcases hQP with ⟨_, hPb⟩ | ⟨_, _, hQfl, hPbl⟩ | ⟨_, _, hN1', _, _⟩
      · exact hNoBoth P hPf hPb
      · exact hNoFlBoth P hPfl hPbl
      · exact hN1' ⟨hPfl, hQbl⟩
    · rcases hQP with ⟨_, hPb⟩ | ⟨_, _, hQfl, hPbl⟩ | ⟨_, _, _, _, hTotQP⟩
      · exact hNoBoth P hPf hPb
      · exact hN1 ⟨hQfl, hPbl⟩
      · unfold BetterTotal at hTotPQ hTotQP
        omega
  have hFloor : ProtectsDignityFloor (BetterLex S) S.floor :=
    fun _ _ hFair hExp => Or.inl ⟨hFair, hExp⟩
  have hFlourish : ProtectsFlourishing (BetterLex S) S.flourish := by
    intro A Z hA_fl hZ_bl hZA
    have hA_d : ∀ u ∈ A, S.floor ≤ u := by
      intro u hu
      have h1 := hA_fl.2 u hu
      have h2 := S.floor_lt
      omega
    rcases hZA with ⟨_, ⟨u, hu, hlt⟩⟩ | ⟨_, _, hZ_fl, _⟩ | ⟨_, _, hGuard, _, _⟩
    · have := hA_d u hu
      omega
    · exact hNoFlBoth Z hZ_fl hZ_bl
    · exact hGuard ⟨hA_fl, hZ_bl⟩
  have hNoSub : ¬ AllowsUnboundedSubstitution (BetterLex S) :=
    fun hSub => unbounded_substitution_excludes_flourishing_guard (BetterLex S) S.flourish hF ⟨hSub, hFlourish⟩
  exact ⟨hCons, hFloor, hFlourish, hNoSub⟩

/-! ### Family M-III: Value Pluralism (Multi-Dimensional Partial Order) -/

/-- A state evaluated along two incommensurable value dimensions (e.g., liberty & welfare). -/
structure PluralOutcome where
  dim1 : Nat
  dim2 : Nat
  deriving DecidableEq

/-- Componentwise Pareto dominance: strictly better only if at least as good in every value and strictly better in one. -/
def ParetoBetter (x y : PluralOutcome) : Prop :=
  (y.dim1 ≤ x.dim1 ∧ y.dim2 ≤ x.dim2) ∧ (y.dim1 < x.dim1 ∨ y.dim2 < x.dim2)

/-
@entry
id: 2.9
kind: theorem
volume: II
lean_name: Ethica.MetaEthics.system_value_pluralism_consistent
depends: [2.2]
title_zh: 相容系统 M-III：价值多元论与偏序家族（及其必然代价）
title_en: Consistent System M-III: Value Pluralism & Partial Orders (and Its Logical Cost)
thesis_zh: 如果认为自由、公平与福利等不同价值根本无法按固定比例折算，也不存在统一的词典先后顺序，便可以通过“放弃完备可比性”得到第三类相容系统——其必然代价是承认某些价值冲突在纯排序里没有唯一最优解。
thesis_en: If distinct values such as liberty and welfare cannot be reduced to one currency or one rigid priority list, dropping total comparability yields a third consistent family—at the cost of admitting genuinely incomparable tragic choices.
prose_zh: |
  前两个家族（后果主义与词典序）都有一个共同假设：任意两个世界，总能分出一个谁高谁低。但以赛亚·伯林等多元论哲学家指出：自由与平等、效率与安全、忠诚与公正，本身就是**不同质的价值**，硬给它们排一个放之四海而皆准的先后顺序，反而会扭曲人类道德经验的真实面貌。

  第三条逻辑上完全相容的出路，是**价值多元论（偏序伦理）**：
  - 当方案甲在所有价值维度上都不差于乙、且至少在一个维度上严格胜出时，明确判定甲优于乙（帕累托支配）；
  - 当方案甲自由度更高但福利更低（例如 `(10, 2)`），而方案乙福利更高但自由度更低（例如 `(2, 10)`）时，系统坦然承认**两者在纯伦理排序下不可比较**。

  我们在 Lean 里严格验证了这个系统的相容性、传递性与它的精确代价：
  - **它保住了什么**：规范一致、传递、尊重多种独立价值而不强行通约；
  - **它必须付出的逻辑代价**：必须放弃**完备可比性**——面对不可比较的价值冲突，纯伦理公理给不出唯一答案，只能交由民主程序、制度协商或个人承担责任的抉择。
prose_en: |
  Both consequentialist and lexicographic systems assume every pair of outcomes can be ranked. Value pluralists such as Isaiah Berlin reject reducing fundamentally distinct goods—like liberty and welfare—to one scale or one rigid hierarchy.

  Branch M-III models outcomes across multiple independent value dimensions using Pareto dominance. Lean proves this partial-order system is consistent and transitive, while explicitly proving its trade-off: total comparability fails. States such as `(10, 2)` and `(2, 10)` are genuinely incomparable, meaning pure ranking leaves room for democratic procedure, negotiation, or tragic choice.
formal_zh: 在双维度价值空间 `PluralOutcome` 上定义帕累托偏序 `ParetoBetter`，证明其满足规范一致性与传递性，同时构造具体状态 `(10, 2)` 与 `(2, 10)` 证出其不满足完备可比性（`¬ HasTotalComparability ParetoBetter Eq`）。
formal_en: Proves `ParetoBetter` on `PluralOutcome` is `IsNormativelyConsistent` and `IsOrderTransitive`, while explicitly proving `¬ HasTotalComparability ParetoBetter Eq` via `(10, 2)` vs. `(2, 10)`.
@end
-/
theorem system_value_pluralism_consistent :
    IsNormativelyConsistent ParetoBetter ∧
    IsOrderTransitive ParetoBetter ∧
    ¬ HasTotalComparability ParetoBetter Eq := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y ⟨⟨h1, h2⟩, hlt⟩ ⟨⟨h3, h4⟩, _⟩
    omega
  · intro x y z ⟨⟨h1, h2⟩, hlt1⟩ ⟨⟨h3, h4⟩, hlt2⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rcases hlt1 with h | h <;> omega
  · intro hTotal
    let a : PluralOutcome := ⟨10, 2⟩
    let b : PluralOutcome := ⟨2, 10⟩
    rcases hTotal a b with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ | hEq
    · simp [a, b] at h2
    · simp [a, b] at h1
    · simp [a, b] at hEq

end Ethica.MetaEthics
