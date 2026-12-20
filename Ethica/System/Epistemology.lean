/-
  Ethica.System.Epistemology
  ===========================
  Volume I of the Constructive System: Fallibilist & Safety-Based Epistemology.
-/

import Ethica.Core.Modal
import Ethica.Core.Audit

namespace Ethica.System

open Ethica.Core

/-
@entry
id: D1.1
kind: definition
volume: I
lean_name: Ethica.System.SafeKnowledge
depends: []
title_zh: 知道一件事，不只是这一次恰好猜对
title_en: Knowing Means More Than Guessing Right Once
thesis_zh: 真正的知识不是在眼下碰巧答对，而是即便换到稍有差异的相近处境里，你的判断依然不会出错。
thesis_en: Genuine knowledge is not getting lucky once; it is holding a belief that would not easily have been wrong in closely similar situations.
prose_zh: |
  想象你抬头看客厅的挂钟，指针指在十二点整，于是你相信“现在是中午十二点”。凑巧的是，眼下确实是十二点——但这块钟其实昨天午夜就已经停了。

  你相信它是十二点，它也确实是十二点，你还有充分理由信任客厅的挂钟。可大多数人都会直觉地摇头：你并不算真正“知道”现在几点，你只是刚好撞上了十二点。

  为什么？因为只要你早一分钟或晚一分钟抬头，你还是会看到指针指着十二点、还是会相信现在是十二点，但那时你就错了。

  因此，我们重新刻画“知识”：只有当一种判断不仅在此时此刻为真，而且在周围相近的情境下也足够可靠、不会轻易出错时，它才配得上被称为**可靠的知识**。
prose_en: |
  Imagine glancing at a wall clock that reads 12:00 and believing it is noon. By sheer coincidence, it actually is noon—yet the clock stopped twelve hours ago.

  Your belief is true, and you had an ordinary reason to trust the clock. Still, you do not really *know* the time: had you looked a minute earlier or later, you would have formed the exact same belief and been wrong.

  We therefore define **Safe Knowledge** around stability: a belief counts as knowledge only when it would still be right across all closely similar situations, not just by accident right now.
formal_zh: 给定刻画“处境相近性”的自反关系 `Close`，主体在现实世界 `w` 对命题 `p` 拥有安全知识，当且仅当主体在 `w` 相信 `p`，且对一切与 `w` 相近的世界 `v`，凡主体相信 `p` 必有 `p v`。
formal_en: Given a reflexive closeness relation `Close`, an agent has `SafeKnowledge` of `p` at `w` iff `Bel p w` and for every `v` with `Close w v`, `Bel p v → p v`.
@end
-/

/-- A safety-epistemic space over worlds `W` with a reflexive closeness relation. -/
structure SafetyFrame (W : Type u) where
  Close : W → W → Prop
  close_refl : IsReflexive Close

/-- Modal Safety definition of Knowledge: believed at `w`, and never falsely believed in any close world. -/
def SafeKnowledge {W : Type u} (F : SafetyFrame W) (Bel : WorldProp W → WorldProp W)
    (p : WorldProp W) (w : W) : Prop :=
  Bel p w ∧ ∀ v, F.Close w v → Bel p v → p v

/-
@entry
id: E1.1
kind: theorem
volume: I
lean_name: Ethica.System.safe_knowledge_is_factive
depends: [D1.1]
title_zh: 凡是真正的知识，必然是真的
title_en: What You Truly Know Cannot Be False
thesis_zh: 只要一种判断满足“在相近处境中稳定可靠”，它所指向的事实就必然在现实中成立。
thesis_en: If a belief is stable across all situations close to reality, then it must be true in reality itself.
prose_zh: |
  人们常说“我以为我知道，后来发现弄错了”——严格来说，那不是“曾经是知识后来变假了”，而是它从一开始就只是误信。

  按照上一节对可靠知识的刻画，我们甚至不需要把“必须为真”硬塞成一条额外规定：因为眼前的现实本身就是离现实最近的情况。既然你在一切相近处境里都不会错，你在现实此刻自然也不会错。可靠自然蕴含真实。
prose_en: |
  When we say "I thought I knew, but I was wrong," what failed wasn't knowledge turning false—it was a belief that was never knowledge in the first place.

  Because reality is trivially close to itself, reliability across all nearby situations automatically guarantees truth right here and now. Reliability entails truth.
formal_zh: 对任意满足自反性的安全框架，安全知识必然满足真理性：`SafeKnowledge F Bel p w → p w`。
formal_en: On any reflexive safety frame, `SafeKnowledge F Bel p w → p w`.
@end
-/
theorem safe_knowledge_is_factive {W : Type u} (F : SafetyFrame W)
    (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (w : W) :
    SafeKnowledge F Bel p w → p w := by
  rintro ⟨hBel, hSafe⟩
  exact hSafe w (F.close_refl w) hBel

/-
@entry
id: E1.2
kind: theorem
volume: I
lean_name: Ethica.System.safe_knowledge_excludes_lucky_guess
depends: [D1.1]
title_zh: 靠运气蒙对，永远不算知识
title_en: A Lucky Guess Never Counts as Knowledge
thesis_zh: 哪怕你此刻碰巧说对了答案，只要稍有风吹草动就会跟着出错，这种信念就绝不是知识。
thesis_en: Even if your belief happens to match the facts today, the mere presence of a nearby mistake disqualifies it as knowledge.
prose_zh: |
  在投资、占卜或盲猜选择题里，人经常因为押对了结果，就误以为自己掌握了规律。

  这条推论把“结果恰好正确”和“真正知道”一刀切开：只要在稍微不同的相近情境中，你的同一套判断方式就会把你带进错误，那你此刻的正确就只是运气。知识考验的不是一次中奖，而是抗干扰的能力。
prose_en: |
  In markets, guesses, and bad arguments, people routinely mistake a lucky outcome for genuine insight.

  This theorem draws an uncompromising line between coincidence and knowledge: if a small, easily realized shift in circumstances would have led your same method into error, your current right answer is mere luck, not knowledge.
formal_zh: 若存在与现实相近的世界 `v` 满足主体相信 `p` 而 `¬ p v`，则主体在 `w` 不具有关于 `p` 的安全知识：`¬ SafeKnowledge F Bel p w`。
formal_en: If `∃ v, F.Close w v ∧ Bel p v ∧ ¬ p v`, then `¬ SafeKnowledge F Bel p w`.
@end
-/
theorem safe_knowledge_excludes_lucky_guess {W : Type u} (F : SafetyFrame W)
    (Bel : WorldProp W → WorldProp W) (p : WorldProp W) (w : W)
    (hNearError : ∃ v, F.Close w v ∧ Bel p v ∧ ¬ p v) :
    ¬ SafeKnowledge F Bel p w := by
  intro ⟨_, hSafe⟩
  obtain ⟨v, hClose, hBelv, hnpv⟩ := hNearError
  exact hnpv (hSafe v hClose hBelv)

/-
@entry
id: E1.3
kind: theorem
volume: I
lean_name: Ethica.System.fallibilist_humility
depends: [D1.1]
title_zh: 知道一件事，不代表你确定无疑地知道自己知道
title_en: Knowing Does Not Guarantee Knowing That You Know
thesis_zh: 人的感官和判断总有微小误差，因此我们可能确实知道某个事实，却依然无权宣称“我百分之百确信自己没看错”。
thesis_en: Because human perception has small margins of error, you can genuinely know a fact without being in a position to know for sure that you know it.
prose_zh: |
  想象你站在远处的草坪上估算一棵树的高度。你的肉眼有一英寸的误差——也就是说，100 英寸和 101 英寸在你眼里看起来一模一样，101 英寸和 102 英寸看起来也一模一样，但 100 英寸和 102 英寸你还是分得清的。

  现在这棵树实际高 100 英寸，你判断“这棵树不到 102 英寸”。你确实**知道**这件事，因为在你的误差范围内（100 或 101 英寸），这句话全都是真的。

  但你能不能因此断定“我确定自己知道它不到 102 英寸”呢？不能！因为从你的眼睛看来，树完全有可能是 101 英寸；而如果它真是 101 英寸，你的误差范围就会延伸到 102 英寸，那样你就不再拥有可靠知识了。

  这就是**认知谦逊**的深层来由：承认自己会受限于判断边界，并不是放弃真理，而是诚实地知道，**“我对了”和“我绝对确定我对了”之间，永远隔着一层安全距离**。
prose_en: |
  Suppose you judge a tree's height by eye with a margin of error of ±1 inch: you cannot tell 100 from 101, or 101 from 102, though you can tell 100 from 102.

  If the tree is actually 100 inches tall, you genuinely *know* it is under 102 inches—every state within your margin of error (100 or 101) makes that true.

  Yet you do *not* safely know that you know it: for all you can tell, the tree might be 101 inches tall, from which 102 inches lies right within error range. Genuine knowledge coexists with principled epistemic humility.
formal_zh: 在自反且对称但不要求传递的 ±1 误差安全框架 `marginSafetyFrame` 上，构造反模型证出 `SafeKnowledge p s0` 成立，而二阶安全知识 `SafeKnowledge (SafeKnowledge p) s0` 不成立。
formal_en: On the reflexive, symmetric, non-transitive margin-of-error frame `marginSafetyFrame`, we exhibit an explicit countermodel where `SafeKnowledge p s0` holds while `SafeKnowledge (SafeKnowledge p) s0` fails.
@end
-/

/-- 3-state perceptual chain with ±1 margin of error (reflexive & symmetric, non-transitive). -/
inductive MarginState where
  | s0 | s1 | s2
  deriving DecidableEq

def marginClose : MarginState → MarginState → Prop
  | .s0, .s0 | .s0, .s1 | .s1, .s0 | .s1, .s1 | .s1, .s2 | .s2, .s1 | .s2, .s2 => True
  | _, _ => False

def marginSafetyFrame : SafetyFrame MarginState where
  Close := marginClose
  close_refl := fun s => by cases s <;> trivial

/-- Agent confidently believes `p` (e.g., "not in state s2") across all states. -/
def alwaysBelieve : WorldProp MarginState → WorldProp MarginState :=
  fun _ _ => True

def notAtExtreme : WorldProp MarginState
  | .s0 => True
  | .s1 => True
  | .s2 => False

theorem fallibilist_humility :
    Countermodel
      (SafeKnowledge marginSafetyFrame alwaysBelieve notAtExtreme .s0)
      (SafeKnowledge marginSafetyFrame alwaysBelieve
        (SafeKnowledge marginSafetyFrame alwaysBelieve notAtExtreme) .s0) where
  premises_hold := by
    refine ⟨trivial, ?_⟩
    intro v hClose _
    cases v
    · trivial
    · trivial
    · exact False.elim hClose
  conclusion_fails := by
    intro ⟨_, hSafe2⟩
    have hAtS1 : SafeKnowledge marginSafetyFrame alwaysBelieve notAtExtreme .s1 :=
      hSafe2 .s1 trivial trivial
    exact hAtS1.2 .s2 trivial trivial

/-
@entry
id: E1.4
kind: theorem
volume: I
lean_name: Ethica.System.evidence_update_preserves_and_gains
depends: [D1.1]
title_zh: 面对真实证据，人的认识只会越来越清晰
title_en: Honest Evidence Only Sharpens What We Know
thesis_zh: 每当你接受一条真实的新证据、划掉那些与事实不符的猜想，你原本真正知道的东西不会丢失，而且你会稳步获得新的知识。
thesis_en: Whenever you incorporate a piece of truthful evidence and rule out possibilities that conflict with it, no genuine prior knowledge is lost and new knowledge is gained.
prose_zh: |
  既然人不是全知的，也做不到绝对确定，那我们追求真理是不是徒劳的？

  当然不是。想象你在破案：一开始有十个嫌疑人。每拿到一条真实可靠的线索，你就划掉几个不可能的人选。线索越多，剩下的可能性越少。

  这个朴素的过程藏着一条极其坚固的规律：划掉假想并不会推翻你之前已经确知的一切，同时，每一条真实线索本身都会立刻成为你新掌握的知识。人类的理性不是一步登天的全知，而是靠一条条真实证据不断收紧边界。
prose_en: |
  If finite minds are neither omniscient nor infallible, is seeking truth hopeless?

  Think of solving a mystery with ten suspects. Each piece of truthful evidence crosses out scenarios that can no longer hold. Nothing you already genuinely knew is lost by narrowing the field, and the new evidence itself becomes part of what you now know. Knowledge grows incrementally by eliminating error.
formal_zh: 以真实证据 `e` 限制认知可达关系（`UpdateRel R e w v := R w v ∧ e v`）后，既有知识得以保持（`Box R p w → Box (UpdateRel R e) p w`）且必获新知 `Box (UpdateRel R e) e w`。
formal_en: Restricting an epistemic relation via `UpdateRel R e w v := R w v ∧ e v` preserves all prior knowledge (`Box R p w → Box (UpdateRel R e) p w`) and yields `Box (UpdateRel R e) e w`.
@end
-/

/-- Restrict an epistemic accessibility relation `R` by truthful evidence `e`. -/
def UpdateRel {W : Type u} (R : W → W → Prop) (e : WorldProp W) : W → W → Prop :=
  fun w v => R w v ∧ e v

theorem evidence_update_preserves_and_gains {W : Type u}
    (R : W → W → Prop) (p e : WorldProp W) (w : W) :
    (Box R p w → Box (UpdateRel R e) p w) ∧
    Box (UpdateRel R e) e w := by
  constructor
  · intro hKp v ⟨hRv, _⟩
    exact hKp v hRv
  · intro v ⟨_, hev⟩
    exact hev

end Ethica.System
