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
title_zh: 帕菲特的难题：算总分太荒唐，算平均分也照样荒唐
title_en: Parfit's Dilemma: Why Both Total and Average Happiness Fail
thesis_zh: 只把每个人的幸福加总，会让你偏爱“海量勉强活着的人”；可要是改算平均幸福，又会闹出“多来一个快乐的人反而让世界变差”的怪事。
thesis_en: Adding up total happiness forces you to prefer billions of barely tolerable lives; switching to average happiness punishes adding happy people and rewards adding suffering ones.
prose_zh: |
  如果用分数来衡量社会有多好，普通人最容易想到两种办法：要么算**总分**（总功利主义），要么算**平均分**（平均功利主义）。

  哲学家德里克·帕菲特展示了这两个办法各自令人窒息的漏洞，我们也把它们全部放进了计算机验证：
  - **算总分的问题（厌恶结论）**：不管一个社会有多幸福，只要把另一个世界的人口堆得足够庞大，哪怕每人每天只比绝望高出微弱的一丁点，总分也一定会碾压前者；
  - **算平均分的问题**：如果一个幸福社会的平均分是 100 分，新加入一个生活非常美满（90 分）的人，竟然会拉低平均分、让社会在道德上“变差”；更荒唐的是，给一个充满痛苦的负分社会（-10 分）再添一个同样在受苦的人（-5 分），平均分竟然上升了！

  纯算术的两种出口都被堵死了，这正是我们在第二卷中引入“尊严底线与繁荣门槛”的真正原因。
prose_en: |
  If you try to score societies purely by arithmetic, two natural formulas come to mind: total happiness or average happiness.

  Derek Parfit revealed fatal flaws in both, and Lean verifies each one: Total Utilitarianism inevitably favors an enormous world of barely worthwhile lives over a thriving society; Average Utilitarianism bizarrely ranks adding a very happy person (90 to an average of 100) as making the world worse, and adding a suffering person (-5 to -10) as making it better. That twin impasse motivates Volume II's dignity-and-flourishing rules.
formal_zh: 证明在总功利主义下对任意群体 `A` 与正数 `ε > 0` 均存在全员福利为 `ε` 的群体 `Z` 满足 `BetterTotal Z A`；并在同一模块中证出平均功利主义的 `average_util_penalizes_happy_addition` 与 `average_util_sadistic_conclusion`。
formal_en: Proves `parfit_repugnant_conclusion` for `BetterTotal`, alongside `average_util_penalizes_happy_addition` and `average_util_sadistic_conclusion` for `BetterAverage`.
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
