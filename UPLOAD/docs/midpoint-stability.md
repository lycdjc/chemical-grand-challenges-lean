# 两次强度测量有误差时，一维格点权重能恢复到什么精度

设 $N=D+1\ge1$，未知散射权重 $a_0,\ldots,a_{N-1}$ 为任意实数。沿用仓库的多项式 $p(z)=\sum_{j=0}^{N-1}a_jz^j$。第 $k$ 个测量点为 $z_k=e^{i\theta_k}$，其中 $\theta_k=(k+1/2)\pi/N$，$0\le k<N$。所有节点互异且在开上半圆内。两次扫描采用同一强度标度，在第二次扫描前将原点的散射振幅增加 $1$。写 $I_{0k}=|p(z_k)|^2$、$I_{1k}=|p(z_k)+1|^2$。

## 逐项误差定理

仪器报告 $Y_{sk}=I_{sk}+e_{sk}$。给定 $\varepsilon\ge0$，对每个 $s\in\{0,1\}$、每个 $k$ 假设 $|e_{sk}|\le\varepsilon$。误差可以带偏差，两次扫描间及不同节点间的误差也可以相关。由 $2N$ 个强度读数计算

$$
\widehat y_k=\frac{Y_{1k}-Y_{0k}-1}{2},\qquad
\widehat a_j=\alpha_j\sum_{k=0}^{N-1}\widehat y_k\cos(j\theta_k),\qquad
\alpha_0=\frac1N,\quad \alpha_j=\frac2N\quad(0<j<N).
$$

则有如下绝对误差界，允许 $D=0$，此时只有常数项。

$$
|\widehat a_0-a_0|\le\varepsilon,\qquad
|\widehat a_j-a_j|\le C_{N,j}\varepsilon\le\sqrt2\,\varepsilon
\quad(0<j<N),\qquad
C_{N,j}=\alpha_j\sum_{k=0}^{N-1}|\cos(j\theta_k)|.
$$

因此正编号格点也满足先前猜想的 $2\varepsilon$ 界。上述 $\sqrt2$ 是对所有 $N$ 和正编号格点同时有效的最佳常数。下文还给出固定 $N,j$ 时 $C_{N,j}$ 的最优性论证。

## 差分、正交性与误差传播

展开单位参考的干涉项，得到 $I_{1k}-I_{0k}-1=2\operatorname{Re}p(z_k)$。因此 $\widehat y_k=y_k+\delta_k$，其中

$$
y_k=\operatorname{Re}p(z_k)=\sum_{i=0}^{N-1}a_i\cos(i\theta_k),
\qquad \delta_k=(e_{1k}-e_{0k})/2,\qquad |\delta_k|\le\varepsilon.
$$

令 $x=m\pi/(2N)$。对 $1\le m<2N$，有 $0<x<\pi$，故 $\sin x>0$。恒等式

$$
2\sin x\cos((2k+1)x)=\sin((2k+2)x)-\sin(2kx)
$$

在 $k=0,\ldots,N-1$ 上求和，右边等于 $\sin(m\pi)-\sin(0)=0$。于是这些 $m$ 均有 $\sum_k\cos(m\theta_k)=0$，而 $m=0$ 时余弦和等于 $N$。将其用于积化和差公式，得到

$$
\sum_{k=0}^{N-1}\cos(i\theta_k)\cos(j\theta_k)=
\begin{cases}
N & i=j=0,\\
N/2 & i=j>0,\\
0 & i\ne j
\end{cases}\qquad(0\le i,j<N).
$$

将 $y_k$ 的余弦展开代入估计式，正交性给出准确的逐项误差恒等式

$$
\widehat a_j-a_j=\alpha_j\sum_{k=0}^{N-1}\delta_k\cos(j\theta_k).
$$

对 $j=0$，误差是 $N$ 个 $\delta_k$ 的平均，绝对值至多为 $\varepsilon$。对 $j>0$，三角不等式给出 $C_{N,j}\varepsilon$。直接使用 $|\cos|\le1$ 得到 $2\varepsilon$。进一步使用柯西–施瓦茨不等式和上面的正交性，

$$
\sum_k|\cos(j\theta_k)|\le
\sqrt{N\sum_k\cos^2(j\theta_k)}=\frac{N}{\sqrt2},
$$

即得 $\sqrt2\,\varepsilon$。误差预算施加在每个原始强度读数上。这里的结论针对中点节点和所写出的逆变换；任意上半圆节点的旧唯一性定理没有对节点间距作要求。

## 对任何恢复方法都成立的下界

先看两个格点。取 $N=2$ 和 $p_\pm(z)=-1/2\pm\sqrt2\,\varepsilon z$。在 $\pi/4,3\pi/4$ 两个节点，分别有 $\cos\theta_k=\pm1/\sqrt2$。令两个扫描通道在两个节点上均报告 $1/4+2\varepsilon^2$。这一组非负读数对 $p_+$、$p_-$ 都符合误差预算，因为实际强度等于共同读数加上或减去 $\sqrt2\,\varepsilon\cos\theta_k$。任何使用两组原始读数的确定性算法都必须返回同一个估计值，而两个可能的一号权重相差 $2\sqrt2\,\varepsilon$。因此至少有一个信号产生不小于 $\sqrt2\,\varepsilon$ 的误差。对常数项，同理取常数多项式 $-1/2\pm\varepsilon$，两个通道都报告 $1/4+\varepsilon^2$，便得到下界 $\varepsilon$。

对固定 $N,j$ 也能得到精确下界。令 $v_k=\varepsilon\operatorname{sgn}(\cos(j\theta_k))$，零点取 $0$。上面的正交关系表明，实余弦采样矩阵为可逆方阵，因此存在实系数的 $h$，次数至多 $N-1$，使 $\operatorname{Re}h(z_k)=v_k$，且 $h_j=C_{N,j}\varepsilon$。取 $p_\pm=-1/2\pm h$，令两次扫描均报告 $1/4+|h(z_k)|^2$。每个报告值与每个候选信号的真值相差至多 $\varepsilon$，两候选的第 $j$ 项相差 $2C_{N,j}\varepsilon$。由此可知，在本仓库允许有符号实权重的模型中，$C_{N,j}\varepsilon$ 等于固定坐标的最坏情形最小误差。这个对任意 $N,j$ 的下界及其非负共同读数也已在 Lean 中验证。

## 与仓库、文献的关系

| 内容 | 本轮对应的 Lean 入口 |
| --- | --- |
| 开上半圆上的中点节点、余弦和与 Gram 矩阵 | `midpointNode_upper`、`midpointNode_injOn`、`midpoint_cos_sum_zero`、`midpoint_gram` |
| 两次实际强度读数到原多项式系数的逆变换及误差恒等式 | `midpoint_exact`、`midpoint_error_identity` |
| 零号项 $\varepsilon$ 和正编号项 $2\varepsilon$ | `midpoint_noise_bound` |
| 每个坐标的 $C_{N,j}\varepsilon$ 及正编号项 $\sqrt2\,\varepsilon$ | `midpoint_error_le_gain`、`midpoint_positive_error` |
| 指定中点逆变换达到逐坐标上界，可选取非负读数 | `midpointGain_attained`、`midpointGain_attained_nonnegative` |
| 任意 $N,j$，任何确定性估计器的逐坐标下界 | `midpoint_coordinate_minimax` |
| 两格点、任意确定性估计器的 $\sqrt2\,\varepsilon$ 下界 | `two_site_midpoint_minimax` |

仓库基线已有单位参考的强度恒等式、无噪声插值恢复及采样数下界，也已在示例程序中使用中点余弦逆变换。本轮把中点正交性、逆变换、原始读数误差上界、两格点实例和任意节点数的逐坐标最优性连成可逐项审计的 Lean 证明。DCT-II 正交性属于经典变换理论。Barmherzig 等人研究过参考辅助相位恢复、参考形状与有噪成像。本轮贡献指本仓库限定模型上的证明与形式化。[Strang，The Discrete Cosine Transform](https://doi.org/10.1137/S0036144598336745) · [SciPy 的 DCT-II 归一化](https://docs.scipy.org/doc/scipy/tutorial/fft.html#type-ii-dct) · [Holographic Phase Retrieval and Reference Design](https://arxiv.org/abs/1901.06453)
