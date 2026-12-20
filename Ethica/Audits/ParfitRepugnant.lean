/-
  Ethica.Ethics.ParfitRepugnant
  ========================================
  [VERDICT: TENSION / IMPOSSIBILITY IN POPULATION ETHICS]
  Derek Parfit, *Reasons and Persons* (1984), Part IV:

  1. Total Utilitarianism inevitably entails the **Repugnant Conclusion**:
     For ANY finite population `A` of arbitrarily blissful lives, and ANY tiny positive
     welfare threshold `ε > 0` ("lives barely worth living"), there exists a large
     population `Z` where EVERY person has welfare only `ε`, yet `Z` is strictly better than `A`.

  2. Attempting to escape via Average Utilitarianism triggers Parfit's dual paradoxes:
     - **Anti-Mere-Addition Paradox**: Adding a VERY happy person (welfare 90) to an
       ecstatic society (average 100) makes the world morally WORSE!
     - **Sadistic Conclusion**: Adding a suffering person (welfare -5) to a miserable
       society (average -10) makes the world morally BETTER!
-/

namespace Ethica.Ethics

/-- A population modeled as a list of individual welfare scores (natural numbers for positive lives). -/
abbrev PosPopulation := List Nat

/-- Total welfare of a population. -/
def totalWelfare (pop : PosPopulation) : Nat :=
  pop.foldl (· + ·) 0

/-- Helper lemma: `foldl (· + ·) acc (List.replicate n x) = acc + n * x`. -/
theorem foldl_add_replicate (n x acc : Nat) :
    (List.replicate n x).foldl (· + ·) acc = acc + n * x := by
  induction n generalizing acc with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih, Nat.succ_mul]
    omega

theorem totalWelfare_replicate (n x : Nat) :
    totalWelfare (List.replicate n x) = n * x := by
  unfold totalWelfare
  rw [foldl_add_replicate]
  omega

/-- Total Utilitarianism ranking: `Z` is strictly better than `A` iff `totalWelfare Z > totalWelfare A`. -/
def BetterTotal (Z A : PosPopulation) : Prop :=
  totalWelfare Z > totalWelfare A

/--
  [PARFIT'S REPUGNANT CONCLUSION]
  For ANY population `A` (no matter how happy or how large) and ANY positive welfare
  level `ε > 0` ("barely worth living"), there exists a population `Z` such that:
    (a) every single individual in `Z` has welfare only `ε`, and
    (b) under Total Utilitarianism, `Z` is strictly better than `A`.
-/
/-
@entry
id: A6
kind: tension
volume: A
lean_name: Ethica.Ethics.parfit_repugnant_conclusion
depends: []
title_zh: 帕菲特厌恶结论：总功利与平均功利的双重困境
title_en: Parfit's Repugnant Conclusion & Average Utilitarian Paradoxes
statement_zh: 在无约束总功利主义下，对任意极度幸福群体 `A`，必存在海量“勉强值得活”群体 `Z` 严格优于 `A`；而改用平均功利主义又会导出惩罚幸福新增与虐待狂结论。
statement_en: Unconstrained Total Utilitarianism entails the Repugnant Conclusion, while Average Utilitarianism triggers anti-mere-addition and sadistic paradoxes.
commentary_zh: |
  纯总量累加与纯均值比较在人口伦理学中均面临结构性悖论，这直接促使本体系第二卷引入尊严底线与繁荣门槛的词典式排序（D2.1 / M2.1）。
commentary_en: |
  Since both total and average aggregation fail, Volume II introduces lexicographic dignity and flourishing guardrails (D2.1 / M2.1).
@end
-/
theorem parfit_repugnant_conclusion (A : PosPopulation) (ε : Nat) (hε : 0 < ε) :
    ∃ Z : PosPopulation, (∀ u ∈ Z, u = ε) ∧ BetterTotal Z A := by
  let n := totalWelfare A + 1
  refine ⟨List.replicate n ε, ?_, ?_⟩
  · intro u hu
    exact List.eq_of_mem_replicate hu
  · unfold BetterTotal
    rw [totalWelfare_replicate]
    have hmul : n * 1 ≤ n * ε := Nat.mul_le_mul_left n hε
    omega

/-! ### Part 2: Why Average Utilitarianism Is NOT a Free Escape -/

/-- Signed population allowing negative welfare (suffering lives). -/
abbrev SignedPopulation := List Int

def totalSigned (pop : SignedPopulation) : Int :=
  pop.foldl (· + ·) 0

/--
  Cross-multiplied exact average comparison for non-empty populations (avoids rational division):
  `avg(P1) > avg(P2)` iff `total(P1) * |P2| > total(P2) * |P1|`.
-/
def BetterAverage (P1 P2 : SignedPopulation) : Prop :=
  P1.length > 0 ∧ P2.length > 0 ∧
  totalSigned P1 * (P2.length : Int) > totalSigned P2 * (P1.length : Int)

/--
  [MERE ADDITION PARADOX FOR AVERAGE UTILITARIANISM]
  Adding a genuinely very happy person (welfare = 90) to a blissfully happy society ([100, 100])
  makes the society strictly WORSE under Average Utilitarianism!
-/
theorem average_util_penalizes_happy_addition :
    BetterAverage [100, 100] [100, 100, 90] := by
  unfold BetterAverage totalSigned
  decide

/--
  [SADISTIC CONCLUSION FOR AVERAGE UTILITARIANISM]
  Adding a suffering person (welfare = -5, a life of net agony) to a miserable society ([-10, -10])
  makes the society strictly BETTER under Average Utilitarianism!
-/
theorem average_util_sadistic_conclusion :
    BetterAverage [-10, -10, -5] [-10, -10] := by
  unfold BetterAverage totalSigned
  decide

end Ethica.Ethics
