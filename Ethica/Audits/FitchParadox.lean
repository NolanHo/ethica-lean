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
title_zh: 菲奇悖论：如果“一切真理都终能被知道”，那我们现在就已经全知了？
title_en: Fitch's Paradox: Does "Every Truth Can Be Known" Collapse Into Omniscience?
thesis_zh: 一句听起来很温和的乐观口号——“世界上没有永远无法被认识的真理”——在经典逻辑下，竟然会硬生生推出“世界上的所有真理现在都已经被知道了”。
thesis_en: A seemingly modest claim—"every truth is at least knowable in principle"—surprisingly forces the absurd conclusion that every truth is already known.
prose_zh: |
  很多思想家既不相信人类已经无所不知，又愿意相信“只要给足时间，任何真理原则上都是可以被人类知道的”。

  1963 年，逻辑学家菲奇发现了一个惊人的逻辑陷阱：假设真有一件“现在还没人知道的真相”（比如“宇宙中存在某颗尚未被发现的岩石，而且现在没人知道它”）。如果“一切真理都原则上可知”，那这句**“它是真的，且现在没人知道它”**本身也必须有可能被人知道。

  可你仔细一想：一旦有人知道了“它是真的，且没人知道它”，那他就同时知道了“它是真的”和“没人知道它”——这立刻自相矛盾！因此，在经典逻辑里，居然根本不可能存在“尚未被知道的真理”。这个令人震撼的悖论提醒我们，必须以更谦逊的有限理性来看待人类认知的边界。
prose_en: |
  It sounds humble to say: "We don't know everything yet, but every truth is at least knowable in principle."

  Frederic Fitch proved a shocking twist: if there exists an unknown truth—say, "P is true and nobody knows P"—then by that principle, someone must be able to know *"P is true and nobody knows P."* Yet knowing that sentence means simultaneously knowing P and knowing nobody knows P, an immediate contradiction! Under classical logic, modest knowability collapses into omniscience.
formal_zh: 在满足真理性、合取分配律与矛盾不可实现规则的抽象认知-模态系统 `FitchSystem` 中，可知性原则 `∀ p w, p w → ◇ K p w` 必然推出全知 `∀ p w, p w → K p w`（Lean 审计显示该推演依赖经典排中律 `Classical.choice`）。
formal_en: In `FitchSystem`, `∀ p w, p w → ◇ K p w` entails `∀ p w, p w → K p w` (relying on classical double-negation elimination, as surfaced by `#print axioms`).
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
