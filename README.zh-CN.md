<div align="center">

# ethica-lean

**哲学为骨，具体学科为肉（Lean 4）**  
*以元认识论与元伦理学为骨架，自然生长出决策科学、统计学、博弈论与社会选择理论*

[English](README.md) | **简体中文** | **[中文全书目录](book/zh/README.md)** | [English Contents](book/en/README.md) | [学科延伸地图与蓝图](book/BLUEPRINT.md)

</div>

---

## 架构理念：哲学为骨，具体学科为肉

**ethica-lean** 不预先替单一哲学学派站队，而是以 **Lean 4** 搭起中立的元认识论与元伦理学骨架，再逐级放松理想假设，让抽象哲学自然生长出概率决策科学、统计推断、博弈论与社会选择理论的具体定理。

全书按章拆分为独立的 Markdown 文档（自带上一章 / 下一章翻页导航），每节正文以平实语言和精确数学展开，下方折叠栏保留完整的 Lean 4 证明。

---

## 章节目录

| 卷次 | 分章与主题 | 阅读入口 |
| :--- | :--- | :--- |
| **第零卷** | **基础概念与逻辑记号** —— 世界状态与命题（`p v`）、相近关系与自反性、传递性与模态视野。 | [中文版](book/zh/vol0/01-foundations.md) · [English](book/en/vol0/01-foundations.md) |
| **第一卷** | **第一章 · 认识论基础** —— JTB → 模态逻辑 → `S5 ⊂ 可错安全 ⊂ 贝叶斯置信`，公共知识鸿沟、克伦威尔法则、顺序无关律、预言证实律与香农信息量。 | [中文版](book/zh/vol1/01-epistemology.md) · [English](book/en/vol1/01-epistemology.md) |
| **第一卷** | **第二章 · 决策科学与统计学** —— 荷兰赌定理（Ramsey / de Finetti）、软贝叶斯与基础比率谬误、信息价值定理（I. J. Good）。 | [中文版](book/zh/vol1/02-decision-science.md) · [English](book/en/vol1/02-decision-science.md) |
| **第一卷** | **第三章 · 博弈论与社会认识论** —— 奥曼一致性定理（Aumann）、信息瀑布（BHW）。 | [中文版](book/zh/vol1/03-game-theory.md) · [English](book/en/vol1/03-game-theory.md) |
| **第二卷** | **第一章 · 元伦理学基础** —— 事实与规范边界、四条结构分歧，以及后果主义、词典序约束、价值多元论三大自洽体系与各自代价。 | [中文版](book/zh/vol2/01-meta-ethics.md) · [English](book/en/vol2/01-meta-ethics.md) |
| **第二卷** | **第二章 · 社会选择与福利经济学** —— 孔多塞多数决投票循环、阿马蒂亚·森的帕累托自由主义悖论。 | [中文版](book/zh/vol2/02-social-choice.md) · [English](book/en/vol2/02-social-choice.md) |
| **第三卷** | **当有限的认知遇上道德抉择** —— 对任意自洽规范标准均成立的三条跨体系规律：风险不对称、“无力查明”与“故意不看”的界线、诚实共享信息的协同效应。 | [中文版](book/zh/vol3/01-epistemic-responsibility.md) · [English](book/en/vol3/01-epistemic-responsibility.md) |

可以从 **[第零卷](book/zh/vol0/01-foundations.md)** 开始按页顺读，或查看 **[中文总目录](book/zh/README.md)** 与 **[跨学科蓝图](book/BLUEPRINT.md)**。

---

## 本地构建与校验

环境要求：[elan / Lean 4](https://lean-lang.org/)（`leanprover/lean4:v4.37.1`）与 Python 3。

```bash
# 1. 编译并验证全部 Lean 4 证明
lake build

# 2. 核验公理依赖并重新生成各章文档与蓝图
python3 scripts/build_book.py

# 3. CI 同步校验
python3 scripts/build_book.py --check
```

---

## 目录结构

```text
book/
├── zh/                # 按章拆分的中文版（vol0/..vol3/）
├── en/                # 按章拆分的英文版（vol0/..vol3/）
└── BLUEPRINT.md       # 跨学科延伸地图与 Mermaid 依赖图
Ethica/
├── Core/              # 可能世界语义与排除/相容元原语
├── Epistemology/      # 第一章 Dialectics、第二章 DecisionTheory、第三章 SocialEpistemology
├── MetaEthics/        # 第一章 Structure/Exclusions/Systems、第二章 SocialChoice
├── Synthesis/         # 第三卷立场中立的认知责任推论
├── Ethics/            # 标准道义逻辑（SDL）
└── Audits/            # 供第一、二卷引用的经典历史证明模块
scripts/
└── build_book.py      # 多文件分章编译器与 CI 校验器
```
