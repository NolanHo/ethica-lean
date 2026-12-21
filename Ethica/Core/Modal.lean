/-
  Ethica.Core.Modal
  ============================
  Kripke possible-world semantics shared across Epistemic Logic and Deontic Ethics.
  Zero external dependencies (pure Lean 4 core).
-/

namespace Ethica.Core

/-
@entry
id: 0.1
kind: definition
volume: 0
lean_name: Ethica.Core.WorldProp
depends: []
title_zh: 什么是“可能世界”与“命题”？
title_en: What Are "Possible Worlds" and "Propositions"?
thesis_zh: “可能世界”指的就是世界可能处于的某种状态，或者可能发生的某种情况；“命题”则是判断某句话在每种情况下是真是假的规则。
thesis_en: A "possible world" simply means a state the world might be in, or a situation that might occur; a "proposition" is a rule telling us whether a statement holds in each state.
prose_zh: |
  在日常思考里，我们经常设想各种情况：“假如今天下午下雨”、“假如挂钟昨晚停了”、“假如排放的废水有毒”。哲学和逻辑学里常说的“可能世界”（通常用字母 `w` 或 `v` 表示），指的就是**世界可能处于的某种状态，或者可能发生的某种情况**。

  那么，什么叫一个**命题**（常记为 `p`）？比如“现在是中午十二点”。这句话在某种状态下为真，在另一种状态下为假。因此在形式系统里，命题被写成一条规则：给它任意一种状态，它回答这句话在该状态下是真是假。

  顺带说明一个 Lean 的书写习惯：数学里常把函数加括号写成 `p(v)`，而 Lean 省略括号、直接用空格隔开，写成 `p v`。在折叠栏的代码里看到 `p v`，直接读作“**命题 `p` 在状态 `v` 下成立**”即可。
prose_en: |
  In everyday thought we constantly entertain scenarios: "what if it rains this afternoon?", "what if the wall clock had stopped?", "what if the runoff is toxic?" Logic calls each such complete scenario a **possible world** (usually written `w` or `v`).

  A **proposition** (`p`)—such as "it is currently noon"—is simply a truth test over scenarios: hand it any world `v`, and it answers whether the claim holds there.

  One small Lean notation note: instead of writing `p(v)` with parentheses, Lean uses a space and writes `p v`. Whenever you see `p v` inside a proof card, simply read it as **"proposition `p` holds in scenario `v`."**
formal_zh: 将可能世界集合 `W` 上的命题 `WorldProp W` 定义为从世界到真值命题的函数 `W → Prop`；记号 `p v` 表示命题 `p` 在世界 `v` 中成立（即 `p(v)`）。
formal_en: Defines `WorldProp W := W → Prop`; the juxtaposition `p v` means proposition `p` holds at world `v`.
@end
-/
/-- A proposition evaluated across possible worlds `W`. -/
abbrev WorldProp (W : Type u) := W → Prop

section Connectives

variable {W : Type u}

def mNot (p : WorldProp W) : WorldProp W := fun w => ¬ p w
def mAnd (p q : WorldProp W) : WorldProp W := fun w => p w ∧ q w
def mOr  (p q : WorldProp W) : WorldProp W := fun w => p w ∨ q w
def mImp (p q : WorldProp W) : WorldProp W := fun w => p w → q w
def mIff (p q : WorldProp W) : WorldProp W := fun w => p w ↔ q w
def mTop : WorldProp W := fun _ => True
def mBot : WorldProp W := fun _ => False

end Connectives

section ModalOperators

variable {W : Type u}

/-
@entry
id: 0.4
kind: definition
volume: 0
lean_name: Ethica.Core.Box
depends: [0.1, 0.2]
title_zh: 什么是“在一切相关处境下都成立”与“存在某种可能”？
title_en: "Holding Across All Relevant Scenarios" vs. "Existing as a Possibility"
thesis_zh: 只要划定了“哪些替代场景与眼下有关”，我们就能用同一把逻辑工具，精确表达“知道”“应当”“有风险”和“被允许”。
thesis_en: Once we specify which alternative scenarios are relevant from here, one single logical pair lets us express knowing, obligation, risk, and permission.
prose_zh: |
  想象你站在一间屋子里，看不见窗外，但能听见雨声。对你而言，哪些场景是你无法排除的？所有“正在下雨”的场景都是可能的，而“万里无云”被排除了。

  逻辑学提炼出两个极其通用的基本操作：
  - **全称视野（在所有相关场景里都为真）**：如果一件事在你当前无法排除的所有场景里都成立，就说你**知道**它；如果一件事在所有道德上理想的场景里都成立，就说你**应当**做它。
  - **存在视野（至少在一个相关场景里为真）**：只要在你无法排除的某个场景里会出现严重伤害，就说这件事**存在可预见风险**；只要在某个道德上可接受的场景里你做了这件事，就说这件事**被允许**。

  整本书横跨认知哲学与伦理学，底层用的其实都是这一对朴素工具。
prose_en: |
  Once a relevance relation picks out which alternative scenarios matter from our current vantage point, two universal operators do almost all the work across both epistemology and ethics:
  - **Universal view (`Box`)**: holds in *every* relevant scenario—capturing knowledge (true across all indistinguishable scenarios) and obligation (true across all morally ideal scenarios).
  - **Existential view (`Dia`)**: holds in *at least one* relevant scenario—capturing epistemic possibility, foreseeable risk, and moral permission.
formal_zh: 给定世界集合 `W` 上的二元关系 `R`，定义全称模态算子 `Box R p w := ∀ v, R w v → p v`（对所有从 `w` 可达的 `v`，`p` 均成立）与存在模态算子 `Dia R p w := ∃ v, R w v ∧ p v`（存在从 `w` 可达的 `v` 使 `p` 成立）。
formal_en: Given relation `R` on `W`, `Box R p w := ∀ v, R w v → p v` and `Dia R p w := ∃ v, R w v ∧ p v`.
@end
-/
/-- Universal modal operator `□`: holds at `w` iff `p` holds at all `R`-accessible worlds. -/
def Box (R : W → W → Prop) (p : WorldProp W) : WorldProp W :=
  fun w => ∀ v, R w v → p v

/-- Existential modal operator `◇`: holds at `w` iff `p` holds at some `R`-accessible world. -/
def Dia (R : W → W → Prop) (p : WorldProp W) : WorldProp W :=
  fun w => ∃ v, R w v ∧ p v

/-- A proposition is globally valid across all worlds. -/
def Valid (p : WorldProp W) : Prop := ∀ w, p w

end ModalOperators

section FrameProperties

variable {W : Type u} (R : W → W → Prop)

/-
@entry
id: 0.2
kind: definition
volume: 0
lean_name: Ethica.Core.IsReflexive
depends: [0.1]
title_zh: 什么是“相近关系”与“自反性”？
title_en: What Are "Closeness Relations" and "Reflexivity"?
thesis_zh: “关系”用来标明哪些替代场景离眼下很近；“自反性”则是一条最起码的常识：任何场景自己一定和自己相近。
thesis_en: A "relation" marks which alternative scenarios lie close to our current one; "reflexivity" states the baseline truism that every scenario is close to itself.
prose_zh: |
  谈论“万一情况稍微变了一点会怎样”时，我们需要一把尺子，把那些**离现实很近、稍有变化就可能发生的替代场景**挑出来——比如“晚一分钟抬头看挂钟”，或者“这棵树实际高了一英寸”。在逻辑里，这把用来判断两个场景是否“相近”或“肉眼无法区分”的尺子，就叫作世界之间的**关系**（比如后面第一卷里的“相近关系”）。

  我们故意不把这把尺子写死成某一个具体例子，因为无论讨论挂钟、树高还是医学化验，都可以套用同一套推理。

  那么，什么叫**自反性（Reflexive）**？意思很简单：**任何状态自己一定和自己相近**（现实本身当然落在“与现实相近的范围”之内）。只有明确写下这一条，形式推演才允许我们从“所有相近状态下都为真”推出“在眼下的现实状态中也一定为真”。

  这里有必要坦诚指出形式化方法的边界：抽象逻辑只规定“相近关系”需要满足哪些结构性质，却**无法凭空规定现实中到底多近才算“足够近”**。在具体问题里，什么情况算相近，仍需要依赖各领域的经验标准（例如仪器的测量误差、医学上的风险阈值）以及人类自身的理性判断来划定。形式体系的作用，是在边界划定之后，保证从前提到结论的推演严密无误。
prose_en: |
  Whenever we ask "what if things had been slightly different?", we need a criterion marking which alternative states are **close** or **indistinguishable** from where we stand—such as glancing at a clock one minute later, or a tree being one inch taller. Logic models this criterion as a binary **relation** between states.

  **Reflexivity** states the baseline requirement that **every state counts as close to itself**. Without stating it explicitly, a proof checker will not let us infer that what holds in all nearby states also holds in the actual state.

  Note an important boundary of formalization: logic specifies the structural rules a closeness relation obeys, but it cannot by itself empirically determine *how close is close enough* in real life. Setting that threshold still relies on domain evidence (such as measurement error or risk standards) and human judgment.
formal_zh: 二元关系 `R : W → W → Prop` 满足自反性（`IsReflexive R`），当且仅当对一切世界 `w`，均有 `R w w` 成立（每个世界皆与自身相关）。
formal_en: A binary relation `R : W → W → Prop` is reflexive (`IsReflexive R`) iff `∀ w, R w w`.
@end
-/
def IsReflexive  : Prop := ∀ w, R w w
def IsSerial     : Prop := ∀ w, ∃ v, R w v
/-
@entry
id: 0.3
kind: definition
volume: 0
lean_name: Ethica.Core.IsTransitive
depends: [0.2]
title_zh: 什么是“传递性”？为什么现实中的感官常常不满足它？
title_en: What Is "Transitivity"—and Why Do Human Senses Break It?
thesis_zh: “传递性”说的是：如果甲和乙差不多、乙和丙差不多，那么甲和丙也一定差不多。可只要有一点点误差累积，这条规律在现实中就会失效。
thesis_en: Transitivity says that if A is indistinguishable from B, and B from C, then A must be indistinguishable from C—a rule that tiny perceptual errors routinely break.
prose_zh: |
  把三张颜色极其接近的色卡排成一排：浅蓝、中蓝、深蓝。你的肉眼分不清浅蓝和中蓝，也分不清中蓝和深蓝——可把浅蓝和深蓝直接并排放在一起时，你一眼就能看出它们颜色不同！

  如果“看不出差别”满足**传递性**，那就意味着你应该也分不清浅蓝和深蓝——但这显然违背现实。正因为现实人类的感官、测量和判断都存在微小误差，**“相近”与“分不清”天生是不具备传递性的**。

  记住这个非常直观的现象：它正是第一卷中证明“我们可能知道一件事，却不能百分之百确信自己知道”（认知谦逊）的关键钥匙。
prose_en: |
  Line up three color swatches: light blue, medium blue, and dark blue. Your eye cannot tell light from medium, nor medium from dark—yet place light and dark side by side and the difference is obvious.

  **Transitivity** would force light and dark to look identical too. Real human perception has small margins of error, which is why closeness and indistinguishability are *not* transitive—the exact key behind Volume I's Theorem of Epistemic Humility.
formal_zh: 二元关系 `R` 满足传递性（`IsTransitive R`），当且仅当对一切世界 `w, v, u`，若 `R w v` 且 `R v u`，必有 `R w u`；在模态逻辑中它等价于正自省公理 `□p → □□p`（见 `axiom_4_iff_transitive`）。
formal_en: `IsTransitive R := ∀ w v u, R w v → R v u → R w u`; in modal correspondence theory it holds iff `□p → □□p` (`axiom_4_iff_transitive`).
@end
-/
def IsTransitive : Prop := ∀ w v u, R w v → R v u → R w u
def IsSymmetric  : Prop := ∀ w v, R w v → R v w
def IsEuclidean  : Prop := ∀ w v u, R w v → R w u → R v u

theorem isSerial_of_isReflexive (h : IsReflexive R) : IsSerial R :=
  fun w => ⟨w, h w⟩

theorem isEuclidean_of_symm_trans (hs : IsSymmetric R) (ht : IsTransitive R) : IsEuclidean R :=
  fun _ v u hwv hwu => ht v _ u (hs _ v hwv) hwu

end FrameProperties

section CorrespondenceTheorems

variable {W : Type u} {R : W → W → Prop}

/-- Distribution Axiom (K): `□(p → q) → (□p → □q)`. Valid on all Kripke frames. -/
theorem axiom_K (p q : WorldProp W) (w : W) :
    Box R (mImp p q) w → Box R p w → Box R q w :=
  fun hpq hp v hR => hpq v hR (hp v hR)

/-- Necessitation Rule (Nec): if `p` holds everywhere, then `□p` holds everywhere. -/
theorem necessitation (p : WorldProp W) (h : Valid p) : Valid (Box R p) :=
  fun _ v _ => h v

/-- Monotonicity (Rule RM): valid implication lifts under `□`. -/
theorem box_monotone {p q : WorldProp W} (h : ∀ w, p w → q w) :
    ∀ w, Box R p w → Box R q w :=
  fun _ hp v hR => h v (hp v hR)

/-- `□` distributes over conjunction in both directions. -/
theorem box_and_iff (p q : WorldProp W) (w : W) :
    Box R (mAnd p q) w ↔ Box R p w ∧ Box R q w := by
  constructor
  · intro h
    exact ⟨fun v hR => (h v hR).1, fun v hR => (h v hR).2⟩
  · rintro ⟨hp, hq⟩ v hR
    exact ⟨hp v hR, hq v hR⟩

/-- Duality between `□` and `◇` (classical). -/
theorem not_box_iff_dia_not (p : WorldProp W) (w : W) :
    ¬ Box R p w ↔ Dia R (mNot p) w := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnd
    apply h
    intro v hR
    apply Classical.byContradiction
    intro hnp
    exact hnd ⟨v, hR, hnp⟩
  · rintro ⟨v, hR, hnp⟩ hb
    exact hnp (hb v hR)

theorem box_not_iff_not_dia (p : WorldProp W) (w : W) :
    Box R (mNot p) w ↔ ¬ Dia R p w := by
  constructor
  · intro hb ⟨v, hR, hp⟩
    exact hb v hR hp
  · intro hnd v hR hp
    exact hnd ⟨v, hR, hp⟩

/-- Axiom T (`□p → p`) holds iff `R` is reflexive. -/
theorem axiom_T_iff_reflexive :
    (∀ p : WorldProp W, ∀ w, Box R p w → p w) ↔ IsReflexive R := by
  constructor
  · intro hT w
    exact hT (fun v => R w v) w (fun _ hR => hR)
  · intro hrefl p w hb
    exact hb w (hrefl w)

/-- Axiom D (`□p → ◇p`) holds iff `R` is serial. -/
theorem axiom_D_iff_serial :
    (∀ p : WorldProp W, ∀ w, Box R p w → Dia R p w) ↔ IsSerial R := by
  constructor
  · intro hD w
    obtain ⟨v, hR, _⟩ := hD mTop w (fun _ _ => trivial)
    exact ⟨v, hR⟩
  · intro hser p w hb
    obtain ⟨v, hR⟩ := hser w
    exact ⟨v, hR, hb v hR⟩

/-- Axiom 4 (`□p → □□p`) holds iff `R` is transitive. -/
theorem axiom_4_iff_transitive :
    (∀ p : WorldProp W, ∀ w, Box R p w → Box R (Box R p) w) ↔ IsTransitive R := by
  constructor
  · intro h4 w v u hwv hvu
    have hb : Box R (fun x => R w x) w := fun _ hR => hR
    exact h4 (fun x => R w x) w hb v hwv u hvu
  · intro htrans p w hb v hwv u hvu
    exact hb u (htrans w v u hwv hvu)

/-- Axiom 5 (`◇p → □◇p`) holds iff `R` is Euclidean. -/
theorem axiom_5_iff_euclidean :
    (∀ p : WorldProp W, ∀ w, Dia R p w → Box R (Dia R p) w) ↔ IsEuclidean R := by
  constructor
  · intro h5 w v u hwv hwu
    have hdia : Dia R (fun x => x = u) w := ⟨u, hwu, rfl⟩
    obtain ⟨x, hvx, hxu⟩ := h5 (fun x => x = u) w hdia v hwv
    rw [← hxu]
    exact hvx
  · intro heuc p w ⟨u, hwu, hpu⟩ v hwv
    exact ⟨u, heuc w v u hwv hwu, hpu⟩

/-- Negative introspection form of Axiom 5 (`¬□p → □¬□p`) on Euclidean frames. -/
theorem axiom_5_neg_of_euclidean (heuc : IsEuclidean R) (p : WorldProp W) (w : W) :
    ¬ Box R p w → Box R (mNot (Box R p)) w := by
  intro hnb v hwv hbv
  rw [not_box_iff_dia_not] at hnb
  obtain ⟨u, hwu, hnpu⟩ := hnb
  exact hnpu (hbv u (heuc w v u hwv hwu))

end CorrespondenceTheorems

end Ethica.Core
