# 二电子薛定谔方程与密度泛函的精确基准

本仓库的二电子薛定谔方程研究包含11个定理，均已纳入根目录的 `Audit.lean`。阅读 `docs/schrodinger-benchmarks.md` 可以看到哈密顿量、推导、物理意义、数值对照及文献。这两个模块也可单独构建，专项审计入口为 `SchrodingerAudit.lean`。

## 复核

在已安装项目指定 Lean 工具链的仓库根目录运行以下命令。Python 部分使用 SymPy。

```sh
lake exe cache get
lake build ElectronicModels.BiasedDimer ElectronicModels.HookeRadial
lake env lean SchrodingerAudit.lean
python examples/hooke_benchmark.py
```

## 验证范围

| 内容 | 结果及复核方式 |
| --- | --- |
| 非对称Hubbard二聚体的最低三次根、显式本征矢、完整六振幅能量下界和取等态 | Lean，`ElectronicModels/BiasedDimer.lean` |
| 基态密度上的约束搜索值和有理数实例 $F_{1,3/2}(3/13)=-33/26$ | Lean，同一模块的 `biased_parametric_functional` 与 `biased_exact_example` |
| Hooke原子两个正半径处的径向薛定谔方程、分离后乘积的方程及右侧尖点导数 | Lean，`ElectronicModels/HookeRadial.lean` |
| Hooke原子的归一化、动能、两种势能、在基态密度上的泛函值及维里关系 | SymPy独立符号积分，`examples/hooke_benchmark.py` |
| 连续哈密顿量的最低性 | 已有解析基态及笔记给出的二次型论证；本次机器验证的连续方程范围为径向方程与尖点 |
| 真实氦原子的变分上界和高精度比较、PBE与BLYP的相关能对比 | 笔记中标注的文献结果 |

测试环境使用 Lean 4.19.0，对应的 mathlib 提交为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。11项新增公开定理进行了单独的传递公理检查，原始输出见 `verification/schrodinger/lean-audit.txt`。本文所用的可解模型和物理结论已有文献，本轮新增的是在原仓库定义上的格点证明、径向方程的形式化以及可复算的基准值。
