<div align="center">

# ethica-lean

**以 Lean 4 探索元认识论与元伦理学**  
*不预设立场，以排除法剔除矛盾组合，推导出各自相容的哲学系统*

[English](README.md) | **简体中文** | **[一页通读中文全书](book/zh/FULL_BOOK.md)** | [Read in English](book/en/FULL_BOOK.md) | [相容系统对照与蓝图](book/BLUEPRINT.md)

</div>

---

## 方法：通过排除法推演，而不是预先兜售立场

**ethica-lean** 不预先替任何特定哲学学派站队，而是沿着元哲学的方法推进：

1. 从最朴素的假设和最中立的基础结构出发，顺着它自身的逻辑往前检验；
2. 严格排除掉内在自相矛盾或发生坍缩的公理组合；
3. 为筛选后留存下来的每一类相容系统构造模型，并明确标出它必须承担的逻辑代价。

全书正文直接由 Lean 4 源码编译为两层：默认展示给所有人看的是不含数学符号的平实正文；点开每节下方的折叠栏，则可以查看形式化陈述、公理依赖与 Lean 4 证明代码。

---

## 内容结构

| 卷次 | 核心内容 | 阅读入口 |
| :--- | :--- | :--- |
| **第零卷** | **基础概念与逻辑记号** —— 讲清世界状态与命题（`p v`）、相近关系与自反性、传递性以及模态视野。 | [中文版](book/zh/vol0-foundations.md) · [English](book/en/vol0-foundations.md) |
| **第一卷** | **元认识论** —— 依次排除纯主观信念、盲猜真信念、JTB 与全知透明理想，自然分叉出三套各自相容的认知系统：**理想 S5**、**有限误差可错系统**与**概率置信度（贝叶斯更新）系统**。 | [中文版](book/zh/vol1-epistemology.md) · [English](book/en/vol1-epistemology.md) |
| **第二卷** | **元伦理学** —— 从事实与规范分离出发，拆出独立的元公理开关，排除单层道义逻辑崩溃、总/均福利悖论等矛盾组合，系统分类三大相容伦理家族：**后果主义**、**词典序约束**与**价值多元偏序**，并逐一证明其精确代价。 | [中文版](book/zh/vol2-ethics.md) · [English](book/en/vol2-ethics.md) |
| **第三卷** | **认知与规范的交叉** —— 不绑定单一学派，对任意相容规范标准均成立的三条通用结构律：不确定性下的风险不对称、认知局限与刻意回避证据的分离、诚实共享信息的保真增知律。 | [中文版](book/zh/vol3-epistemic-ethics.md) · [English](book/en/vol3-epistemic-ethics.md) |

推荐直接打开 **[一页通读全书 `book/zh/FULL_BOOK.md`](book/zh/FULL_BOOK.md)**，或在 **[`book/BLUEPRINT.md`](book/BLUEPRINT.md)** 查看完整的相容系统对照矩阵与依赖图。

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
└── BLUEPRINT.md       # 相容系统对照矩阵与 Mermaid 依赖图
Ethica/
├── Core/              # 可能世界语义与排除/相容元原语
├── Epistemology/      # 多主体框架与第一卷排除演进及三大相容分支
├── MetaEthics/        # 第二卷元公理开关、排除定理与三大相容伦理家族
├── Synthesis/         # 第三卷立场中立的认知责任推论
├── Ethics/            # 标准道义逻辑（SDL）
└── Audits/            # 供第一、二卷引用的经典历史证明模块
scripts/
└── build_book.py      # 书稿编译器与 CI 校验器
```
