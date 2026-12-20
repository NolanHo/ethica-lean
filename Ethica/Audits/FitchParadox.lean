/-
  Ethica.Epistemology.FitchParadox
  ===========================================
  [VERDICT: TENSION / COLLAPSE]
  Frederic Fitch's Knowability Paradox (1963):
  A devastating formal critique of Verificationism / Anti-Realism.

  Premise ("Modest Knowability"): Every truth is in principle knowable (`∀ p, p → ◇ K p`).
  Conclusion ("Omniscience Collapse"): Every truth is ALREADY known (`∀ p, p → K p`).

  Notice how minimal the required axioms are: we do not even need S5 introspection!
  Only factivity (`K p → p`), conjunction distribution (`K(p ∧ q) → Kp ∧ Kq`),
  and the rule that logical contradictions are impossible (`(∀ w, ¬ p w) → ∀ w, ¬ ◇ p w`).
-/

import Ethica.Core.Modal

namespace Ethica.Epistemology

open Ethica.Core

/-- Minimal abstract epistemic-alethic system required for Fitch's proof. -/
structure FitchSystem (W : Type u) where
  K      : WorldProp W → WorldProp W
  Poss   : WorldProp W → WorldProp W
  K_fact : ∀ p w, K p w → p w
  K_and  : ∀ p q w, K (mAnd p q) w → K p w ∧ K q w
  poss_impossible : ∀ p, (∀ w, ¬ p w) → ∀ w, ¬ Poss p w

section FitchProof

variable {W : Type u} (S : FitchSystem W)

/--
  Lemma (Moore's Epistemic Blindspot):
  No agent can ever know a Moorean conjunction `p ∧ ¬ K p`.
-/
theorem moore_unknowable (p : WorldProp W) (w : W) :
    ¬ S.K (mAnd p (mNot (S.K p))) w := by
  intro hK
  have ⟨hKp, hKnKp⟩ := S.K_and p (mNot (S.K p)) w hK
  have hnKp : ¬ S.K p w := S.K_fact (mNot (S.K p)) w hKnKp
  exact hnKp hKp

/--
  Therefore, knowing `p ∧ ¬ K p` is logically impossible everywhere (`¬ ◇ K (p ∧ ¬ K p)`).
-/
theorem moore_unknowable_impossible (p : WorldProp W) (w : W) :
    ¬ S.Poss (S.K (mAnd p (mNot (S.K p)))) w :=
  S.poss_impossible _ (moore_unknowable S p) w

/--
  [FITCH'S KNOWABILITY PARADOX]
  If every truth is knowable (`∀ p w, p w → ◇ K p w`),
  then there are NO unknown truths: every truth is already known (`∀ p w, p w → K p w`).
-/
/-
@entry
id: A2
kind: tension
volume: A
lean_name: Ethica.Epistemology.fitch_omniscience_collapse
depends: []
title_zh: 菲奇可知性悖论：温和验证主义坍缩为全知论
title_en: Fitch's Knowability Paradox: Collapse into Omniscience
statement_zh: 仅需真理性、合取分配律与矛盾不可实现原则，“一切真理原则上可知（∀p, p → ◇Kp）”必然推出“一切真理已被知晓（∀p, p → Kp）”。
statement_en: Under minimal epistemic axioms, modest verificationism ("every truth is knowable") deductively collapses into omniscience ("every truth is already known").
commentary_zh: |
  更精彩的是 Lean 的公理审计：`#print axioms` 自动揭示该证明依赖经典排中律（`Classical.choice`），
  精准定位了直觉主义哲学家（如 Dummett）反击菲奇悖论的逻辑出口，也促使本体系第一卷采纳有限可错论而非极端验证主义。
commentary_en: |
  Notably, Lean's `#print axioms` reveals that this collapse relies on classical double-negation elimination (`Classical.choice`),
  pinpointing the exact intuitionistic escape route debated in analytic philosophy.
@end
-/
theorem fitch_omniscience_collapse
    (hKnowable : ∀ p w, p w → S.Poss (S.K p) w) :
    ∀ p w, p w → S.K p w := by
  intro p w hp
  apply Classical.byContradiction
  intro hnKp
  have hMoore : mAnd p (mNot (S.K p)) w := ⟨hp, hnKp⟩
  have hPossK : S.Poss (S.K (mAnd p (mNot (S.K p)))) w := hKnowable _ w hMoore
  exact moore_unknowable_impossible S p w hPossK

/--
  Contrapositive formulation (Joint Inconsistency):
  Modest Knowability + Non-Omniscience ("there exists at least one unknown truth")
  jointly derive `False`.
-/
theorem fitch_paradox_inconsistent
    (hKnowable : ∀ p w, p w → S.Poss (S.K p) w)
    (hNonOmniscient : ∃ p w, p w ∧ ¬ S.K p w) : False := by
  obtain ⟨p, w, hp, hnKp⟩ := hNonOmniscient
  exact hnKp (fitch_omniscience_collapse S hKnowable p w hp)

end FitchProof

/--
  Non-vacuity sanity check: any reflexive epistemic relation + any alethic modal relation
  instantiates `FitchSystem`, proving the paradox genuinely bites standard Kripke logic.
-/
def kripkeFitchSystem {W : Type u} (KRel AlethicRel : W → W → Prop)
    (hRefl : IsReflexive KRel) : FitchSystem W where
  K := Box KRel
  Poss := Dia AlethicRel
  K_fact := axiom_T_iff_reflexive.mpr hRefl
  K_and := fun p q w h => (box_and_iff p q w).mp h
  poss_impossible := fun _ hImpossible _ ⟨v, _, hpv⟩ => hImpossible v hpv

end Ethica.Epistemology
