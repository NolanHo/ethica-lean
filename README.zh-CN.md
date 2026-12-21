<div align="center">

# ethica-lean

**一本写给普通人读、并由计算机验证的哲学小书（Lean 4）**  
*正文零数学符号，打开就能顺畅读完 · 点开每节下方的折叠卡片即可查验零 `sorry` 的 Lean 4 机器证明*

[English](README.md) | **简体中文** | **[一页通读中文全书](book/zh/FULL_BOOK.md)** | [Read in English](book/en/FULL_BOOK.md) | [全体系依赖蓝图](book/BLUEPRINT.md)

</div>

---

## 直接开始阅读（无需懂逻辑符号或编程）

好的哲学应该让任何有好奇心的普通人都能顺畅读进去，同时又足够严谨，经得起计算机逐行检查。

在 **ethica-lean** 中，每一节内容都由 Lean 4 源码自动编译成**两层**：
- **默认展示给所有人看的正文**：没有数学公式、没有代码变量名，只有一句清晰的核心命题、一个生活里的例子和平实流畅的推演——像读一本小册子一样从头读到尾即可。
- **默认折叠的硬核验证卡片**：只要你对某条结论的严密性产生怀疑，随时点开折叠栏，就能看到严格形式陈述、`#print axioms` 公理审计与零 `sorry` 的 Lean 4 机器证明。

| 卷次 | 这一卷在回答什么问题？ | 直接阅读 |
| :--- | :--- | :--- |
| **第零卷** | **开始之前：基本概念与记号** —— 讲清什么是可能世界、命题与 `p v`、相近关系、自反性、传递性与模态视野。 | [中文版](book/zh/vol0-foundations.md) · [English](book/en/vol0-foundations.md) |
| **第一卷** | **我们凭什么说自己“知道”？** —— 从停摆的钟说起，重新理解可靠知识、认知谦逊与诚实面对证据。 | [中文版](book/zh/vol1-epistemology.md) · [English](book/en/vol1-epistemology.md) |
| **第二卷** | **怎样的世界才算“更好”？** —— 为什么不能拿一个人的尊严去换多数人的快乐，以及犯错之后该如何补救。 | [中文版](book/zh/vol2-ethics.md) · [English](book/en/vol2-ethics.md) |
| **第三卷** | **看不清未来时，人该怎么负责任地行动？** —— 风险面前的谨慎、“故意不看”的责任，以及为什么诚实对话比独断更接近真相。 | [中文版](book/zh/vol3-epistemic-ethics.md) · [English](book/en/vol3-epistemic-ethics.md) |
| **附录** | **历史上七个著名的思想陷阱** —— 停摆的钟、菲奇悖论、休谟铡刀、爽约的邻居、帕菲特难题与康德撒谎借钱测试。 | [中文版](book/zh/appendix-audits.md) · [English](book/en/appendix-audits.md) |

推荐直接打开 **[一页通读全书 `book/zh/FULL_BOOK.md`](book/zh/FULL_BOOK.md)**；如果想看整套思想的逻辑脉络，可以查看 **[Mermaid 依赖图谱与公理账本 `book/BLUEPRINT.md`](book/BLUEPRINT.md)**。

---

## 背后的单源验证机制

致敬斯宾诺莎《几何秩序证明的伦理学》（*Ethica, ordine geometrico demonstrata*），本书每一条结论的唯一真理源都写在纯 Lean 4 核心库（`Ethica/`，零外部重依赖）中。运行 `python3 scripts/build_book.py` 会自动完成：

1. 调用 `lake env lean` 核验所有 Lean 声明并抽取 `#print axioms` 真实公理足迹；
2. 一旦检测到任何 `sorryAx` 立即报错中止，确保书里不混入未经验证的推论；
3. 自动编译生成中/英文分卷、一页通读全书与 Mermaid 依赖蓝图，并由 GitHub Actions CI 守卫同步。

---

## 本地构建与校验

环境要求：[elan / Lean 4](https://lean-lang.org/)（`leanprover/lean4:v4.37.1`）与 Python 3。

```bash
# 1. 编译并验证全部 Lean 4 证明（零 sorry）
lake build

# 2. 执行公理审计并重新生成中/英文可读小书与蓝图
python3 scripts/build_book.py

# 3. CI 漂移校验（确认书稿与 Lean 源码完全同步）
python3 scripts/build_book.py --check
```

---

## 目录结构

```text
book/
├── zh/                # 中文可读哲学小书（FULL_BOOK.md + 分卷）
├── en/                # 英文可读哲学小书（FULL_BOOK.md + 分卷）
└── BLUEPRINT.md       # 自动生成的 Mermaid 依赖图谱与公理审计总表
Ethica/
├── Core/              # Kripke 可能世界语义与验证原语
├── Epistemology/      # 多主体 S5 知识、KD45 信念与公共知识
├── Ethics/            # 标准道义逻辑（SDL）与 Ross 悖论
├── System/            # 正面哲学体系三卷
└── Audits/            # 附录：七个哲学史经典思想实验
scripts/
└── build_book.py      # 哲学小书编译器与 CI 校验器
```
