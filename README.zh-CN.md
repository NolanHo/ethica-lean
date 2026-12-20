<div align="center">

# ethica-lean

**以 Lean 4 构筑机器可验证的公理化哲学体系**  
*致敬斯宾诺莎《伦理学》—— 可错论认知哲学 · 公理化尊严伦理学 · 认知伦理学*

[English](README.md) | **简体中文** | [阅读中文专著](book/zh/README.md) | [Read English Edition](book/en/README.md) | [全体系依赖蓝图](book/BLUEPRINT.md)

</div>

---

## 愿景

受斯宾诺莎《几何秩序证明的伦理学》（*Ethica, ordine geometrico demonstrata*）以及罗素、维特根斯坦逻辑原子主义传统的启发，**ethica-lean** 尝试借助 **Lean 4（依赖类型论）**，自底向上构建一座**正面立论、公理显式、推演可机检**的哲学体系。

对哲学史经典论证的批判与反模型检验被收编为**附录（哲学史公理检验）**，用以阐明传统理论的结构性局限；而体系的主干则是正面建构：显式声明认知与伦理公理，并在零 `sorry`、零隐含前提的约束下推演核心命题。

> **单源双生：机器验证与人类可读并重**  
> 人类读者无需阅读 Lean 代码即可完整领会哲学论述，而严谨推理亦不应将隐含前提藏匿于自然语言修辞之后。  
> 本仓库的全部定义、公理与定理均以 Lean 4（`Ethica/`）为唯一真理源，由 [`scripts/build_book.py`](scripts/build_book.py) 实时执行 `#print axioms` 审计，并自动编译为**流畅可读的中/英文哲学专著**（`book/`）与 **Mermaid 全体系依赖蓝图**（`book/BLUEPRINT.md`）。

---

## 体系架构：正面三卷与哲学史附录

| 卷次 | 核心主题 | 正面立论与已验证核心命题 | 人类可读章节 |
| :--- | :--- | :--- | :--- |
| **第一卷** | **可错论认知哲学** | 摒弃脆弱的 JTB，以**模态安全条件（`D1.1`）**正面定义知识；证明真理性（`E1.1`）、排斥认知运气（`E1.2`）、**认知谦逊定理**（`E1.3`）与真实证据增知律（`E1.4`）。 | [中文版](book/zh/vol1-epistemology.md) · [English](book/en/vol1-epistemology.md) |
| **第二卷** | **公理化尊严伦理学** | 遵循休谟铡刀的界限，显式声明**尊严底线与繁荣门槛公理**（`A2.1`），建立三层词典式道德排序（`D2.1`）；证明**帕菲特厌恶结论阻断定理**（`M2.1`）、**少数人尊严不可牺牲定理**（`M2.2`）与**有限世界次优补救义务存在定理**（`M2.3`）。 | [中文版](book/zh/vol2-ethics.md) · [English](book/en/vol2-ethics.md) |
| **第三卷** | **认知伦理学（合流）** | 将有限认知与尊严底线融为一体，证明**不确定性下的谨慎原则**（`EM3.1`）、**故意无知不可免责定理**（`EM3.2`）与**理性对话的认知协同定理**（`EM3.3`）。 | [中文版](book/zh/vol3-epistemic-ethics.md) · [English](book/en/vol3-epistemic-ethics.md) |
| **附录** | **哲学史公理检验** | 以 Lean 4 检验 **Gettier 反例**（`A1`）、**菲奇可知性悖论**（`A2`）、**Williamson KK 反驳**（`A3`）、**休谟铡刀**（`A4`）、**齐硕姆悖论**（`A5`）、**帕菲特厌恶结论**（`A6`）与**康德虚假承诺**（`A7`），作为正面体系公理选型的历史依据。 | [中文版](book/zh/appendix-audits.md) · [English](book/en/appendix-audits.md) |

查看完整的 Mermaid 公理依赖图谱与 `#print axioms` 实时审计总表：[`book/BLUEPRINT.md`](book/BLUEPRINT.md)。

---

## 文学化形式哲学编译流程

1. **在 `Ethica/` 中完成 Lean 4 形式化证明**：纯 Lean 4 核心库、零外部重依赖，秒级增量编译。
2. **同源撰写双语哲学论述**：在每条 Lean 公理、定义与定理旁编写结构化 `@entry` 注释（含编号、中英文陈述与哲学阐释）。
3. **一键审计与生成专著**（`python3 scripts/build_book.py`）：
   - 调用 `lake env lean` 核验所有声明的类型并提取 `#print axioms` 公理足迹；
   - 一旦检测到 `sorryAx` 立即报错中止，确保专著中的每条结论均有 100% 机检背书；
   - 自动生成 `book/zh/`、`book/en/` 可读专著与 `book/BLUEPRINT.md`，每条命题下方附带可折叠的 Lean 证明卡片与源码定位。

---

## 本地构建与校验

环境要求：[elan / Lean 4](https://lean-lang.org/)（`leanprover/lean4:v4.37.1`）与 Python 3。

```bash
# 1. 编译并验证全部 Lean 4 证明（零 sorry）
lake build

# 2. 执行公理审计并重新生成中/英文哲学专著与依赖蓝图
python3 scripts/build_book.py

# 3. CI 漂移校验（确认可读专著与 Lean 源码完全同步）
python3 scripts/build_book.py --check
```

---

## 目录结构

```text
Ethica/
├── Core/              # Kripke 可能世界语义（K/T/D/4/5 一阶对应定理）与审计原语
├── Epistemology/      # 多主体 S5 知识逻辑、KD45 信念逻辑与公共知识
├── Ethics/            # 标准道义逻辑（SDL）与 Ross 悖论
├── System/            # 正面哲学体系三卷（认知哲学 · 尊严伦理学 · 认知伦理学）
└── Audits/            # 附录：哲学史经典论断的机械检验与反模型
book/
├── zh/                # 自动生成的中文可读哲学专著
├── en/                # 自动生成的英文可读哲学专著
└── BLUEPRINT.md       # 自动生成的 Mermaid 依赖图谱与公理审计总表
scripts/
└── build_book.py      # 哲学专著自动编译器与 CI 校验器
```
