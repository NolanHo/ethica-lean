<div align="center">

# ethica-lean

**哲学为骨，具体学科为肉（Lean 4）**  
*以元认识论与元伦理学为骨架，自然生长出决策科学、统计学、博弈论与社会选择理论*

[English](README.md) | **简体中文** | **[一页通读中文全书](book/zh/FULL_BOOK.md)** | [Read in English](book/en/FULL_BOOK.md) | [学科延伸地图与蓝图](book/BLUEPRINT.md)

</div>

---

## 架构理念：哲学为骨，具体学科为肉

**ethica-lean** 不预先替单一哲学学派站队，而是以 **Lean 4** 搭起最中立的元认识论与元伦理学骨架，再逐级放松理想假设，让抽象哲学自然生长出概率决策科学、统计推断、博弈论与社会选择理论的具体定理。

全书由 Lean 4 源码直接编译为两层：正文用平实清晰的语言（并在引入概率后辅以精准数学公式）展开；每节下方的折叠栏则完整保留形式陈述、公理依赖与 Lean 4 证明。

---

## 内容结构

| 卷次 | 分章与延伸学科 | 阅读入口 |
| :--- | :--- | :--- |
| **第零卷** | **基础概念与逻辑记号** —— 世界状态与命题（`p v`）、相近关系与自反性、传递性与模态视野。 | [中文版](book/zh/vol0-foundations.md) · [English](book/en/vol0-foundations.md) |
| **第一卷** | **我们如何认识世界？**<br>• **第一章（认识论基础）**：JTB → 模态逻辑 → `S5 ⊂ 可错安全 ⊂ 贝叶斯置信`，公共知识鸿沟、克伦威尔法则、顺序无关律、预言证实律与香农信息量。<br>• **第二章（决策科学与统计学）**：荷兰赌定理（Ramsey / de Finetti）、软贝叶斯与基础比率谬误、信息价值定理（I. J. Good）。<br>• **第三章（博弈论与社会认识论）**：奥曼一致性定理（Aumann）、信息瀑布（BHW）。 | [中文版](book/zh/vol1-epistemology.md) · [English](book/en/vol1-epistemology.md) |
| **第二卷** | **道德判断的结构与分歧**<br>• **第一章（元伦理学基础）**：事实与规范边界、四条结构分歧，以及后果主义、词典序约束、价值多元论三大自洽体系与各自代价。<br>• **第二章（社会选择与福利经济学）**：孔多塞多数决投票循环、阿马蒂亚·森的帕累托自由主义悖论。 | [中文版](book/zh/vol2-ethics.md) · [English](book/en/vol2-ethics.md) |
| **第三卷** | **当有限的认知遇上道德抉择** —— 对任意自洽规范标准均成立的三条跨体系规律：不确定性下的风险不对称、“无力查明”与“故意不看”的界线、诚实共享信息的协同效应。 | [中文版](book/zh/vol3-epistemic-ethics.md) · [English](book/en/vol3-epistemic-ethics.md) |

推荐直接打开 **[一页通读全书 `book/zh/FULL_BOOK.md`](book/zh/FULL_BOOK.md)**，或在 **[`book/BLUEPRINT.md`](book/BLUEPRINT.md)** 查看完整的跨学科延伸地图与依赖图。

---

## 本地构建与校验

环境要求：[elan / Lean 4](https://lean-lang.org/)（`leanprover/lean4:v4.37.1`）与 Python 3。

```bash
# 1. 编译并验证全部 Lean 4 证明
lake build

# 2. 核验公理依赖并重新生成中/英文书稿与蓝图
python3 scripts/build_book.py

# 3. CI 同步校验
python3 scripts/build_book.py --check
```

---

## 目录结构

```text
book/
├── zh/                # 中文可读全书（FULL_BOOK.md + 分卷）
├── en/                # 英文可读全书（FULL_BOOK.md + 分卷）
└── BLUEPRINT.md       # 跨学科延伸地图与 Mermaid 依赖图
Ethica/
├── Core/              # 可能世界语义与排除/相容元原语
├── Epistemology/      # 第一章 Dialectics、第二章 DecisionTheory、第三章 SocialEpistemology
├── MetaEthics/        # 第一章 Structure/Exclusions/Systems、第二章 SocialChoice
├── Synthesis/         # 第三卷立场中立的认知责任推论
├── Ethics/            # 标准道义逻辑（SDL）
└── Audits/            # 供第一、二卷引用的经典历史证明模块
scripts/
└── build_book.py      # 卷/章/节三级书稿编译器与 CI 校验器
```
