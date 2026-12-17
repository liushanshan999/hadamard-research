# 四等份中点方核

2026-12-15。四等份指中点层的四类等权支集。这里得到的是具有指定 Gram 的两层符号方核，**不是 Hadamard 方阵**。所需的外部移位与此核之间还存在[奇偶障碍](parity.md)。

## 1. 为什么试四等份

沿用[余项笔记](residual.md)第 4 节的三掩码，限制前两个常数方向平衡。记 \(l_j,e_j,m_j\) 分别为 \(I,U,J_P\) 的系数，在这一类里都是偶数。令 \(\alpha=l/2,\beta=e/2,\gamma=m/2\)，按组记
\[
 v=\alpha^2+P\beta^2,\quad d=2\alpha\beta,\quad
 s=\beta^2-2\alpha\gamma-P\gamma^2 .
\]
四分之一平方在对比方向上为 \(v+du\)，在常数方向为 \(v-Ps\)。定义
\[
 \Phi(v,d)=v_0-v_1+v_2-v_3+d_0-d_1-d_2+d_3+4(v_2-v_1).
\]
四阶 Walsh 符号函数有 16 种，三掩码的 \(16^3\) 种组合中平衡者 576 种。[枚举](../checks/midpoint.py)对 \(P=1,5\bmod8\) 逐一核对 \(\Phi=0\bmod8\)。系数对 \(P\) 至多一次，故覆盖 \(P=1\bmod4\) 的全部情形。

进一步固定 \(P=1\bmod128\)、二次幂 \(K\ge128\)，并要求两普通方向的首项质量相等。对固定恒等层和 \(d_*=1,2,4\) 份等权中点层，记 \(V,D,S\) 为各份在 \(P=1\) 时 \(v,d,s\) 的分量和。筛选取 \(\rho=V_1-V_2\bmod 8d_*\) 代表 \(d_*(P-1)/K\) 的低位，依次检查
\[
\begin{split}
 4d_*+\Phi(V,D)&=0\bmod32d_*,\\
 D_j&=0\bmod8d_*,\quad V_2-V_3=0\bmod16d_*,\\
 \sum(\gamma_2^2-\gamma_3^2)/4&=0\bmod4d_*,\\
 4(d_*-\rho)+V_0-V_1&=0\bmod16d_*,\qquad S_2,S_3=\rho\bmod4d_* .
\end{split}
\]
这些是特定筛选条件，不能脱离相应整除和首项假设使用。85 个不同参数向量在单块、两等份时分别有 85、3655 种多重组合，均未通过；四等份在 2331890 种中留下 34 种。[记录](../checks/midpoint.json)另包含四例双层直接乘法，其中那个两份模板的 \(\Phi=-16KP\)，不被 \(32K\) 整除。以下对选出的四份结构重新直接证明，不以通过筛选作为构造依据。

## 2. 因子和支集

记 \(K=2^k,\ k\ge3,\ m=K/4\)。\(X\) 交换两个坐标，\(Z=\operatorname{diag}(1,-1),\ J=ZX,\ W=X+Z,\ R=JW\)，\(W_i=W^{\otimes i}\)。置 \(w=W_{k-2},\ v=R\otimes W_{k-3}\)，\(c=\sum_{j=0}^{k-3} I_{2^{k-3-j}}\otimes J\otimes W_j\)。则 \(c^T=-c,\ cc^T=(m-1)I_m\)，\(w^2=v^2=mI_m\)，且 \(w,v,c\) 两两反交换。对 \(c\) 的每一项，在 \(J\) 所在位有一次反交换；\(v\) 的首位 \(R\) 与 \(J,W\) 都反交换。

写 \(A=I_{K/2}\otimes J\)，省略张量号时仍按首位、中间 \(m\) 位空间、末位排列：
\[
\begin{array}{ll}
 L_-=I_2\otimes c\otimes W,& L_+=J\otimes w\otimes W,\quad L=L_-+L_+,\\
 N=Z\otimes c\otimes W+J\otimes v\otimes R,&
 a=Z\otimes w\otimes W,\quad b=I_2\otimes v\otimes W,\\
 d=X\otimes v\otimes R,&e=X\otimes w\otimes I_2,\quad f=J\otimes v\otimes J.
\end{array}
\]

逐因子相乘，\(A,L_-,L_+\) 两两反交换且斜对称，权为 \(1,K/2-2,K/2\)。\(N\) 的两项有三处反交换，故也斜对称且互相消项。\(a,b,d,e,f\) 对称，有
\[
L L^T=N N^T=(K-2)I,\qquad
a^2=b^2=d^2=K/2\,I,\quad e^2=f^2=K/4\,I,
\]
其中 \(a\) 与 \(b,d,e,f\) 分别反交换；\(a,b\) 均与 \(A,L_-,L_+\) 反交换；\(a,d,f\) 与 \(N\) 反交换，\(e\) 与 \(L\) 反交换。注意 \(Lf+fL\) **没有**变为零，修正方式是在第 3 组使用 \(N\) 代替 \(L\)。六组因子实验中，原误差最大元素绝对值为 \(K/2\)，代换后为零。

## 3. 两层矩阵及八个谱量

取素数 \(P\equiv1\pmod4\)，\(J_P\) 是全一阵，\(U\) 是对称 Paley 阵，\(E_\pm=(J_P-I_P\pm U)/2\)，\(F_i\) 为四阶 Walsh 列外积。记 \(G=(2I_4-F_0)\otimes I_P\)。在实际坐标令
\[
\begin{split}
 T={}&I_K\otimes(F_2\otimes E_++F_3\otimes E_-+G)+A\otimes F_0\otimes(I_P-U)\\
 &+\tfrac12[L\otimes(F_2-F_0)+N\otimes(F_1+F_3)]\otimes I_P
 +(L_--L_+)\otimes F_0\otimes U,\\
 M={}&a\otimes G+b\otimes F_0\otimes U+d\otimes F_1\otimes I_P
 +e\otimes F_2\otimes U+f\otimes F_3\otimes U .
\end{split}
\]
对 \(T\)，\(I_K,A,L\) 支集分割全阵，且 \(|N|=|L|\)。在 \(L\) 的支集上，\((F_2-F_0)/2\) 与 \((F_1+F_3)/2\) 恰为互补符号支集。对 \(M\)，有 \(|a|=|b|,\ |a|+|d|=\mathbf1,\ |d|=|e|+|f|\)。结合 \(U\) 与 \(I_P\) 的互补支集，\(T,M\) 均为全符号阵。于是得到 \(8KP\) 阶符号矩阵
\[
 C=I_2\otimes T+J_2\otimes M,\qquad TM^T=MT^T.
\]
这里 \(J_2\) 指斜阵 \(J\)，非全一阵。上式的相容性可在共同特征方向上证明。令 \((u,j)=(\pm\sqrt P,0)\) 或 \((0,P)\) 为 \(U,J_P\) 的对应特征值。四组中，\(T,M\) 的系数依次为
\[
\begin{array}{c|l|l}
 &T_i&M_i\\\hline
0&-2I_K+4(1-u)A-2L+4u(L_--L_+)&-2a+4ub\\
1&2I_K+2N&2a+4d\\
2&2(j+u)I_K+2L&2a+4ue\\
3&2(j-u)I_K+2N&2a+4uf
\end{array}
\]
每行 \(M_i\) 对称且与 \(T_i\) 的斜部分反交换，所以 \(T_iM_i^T=M_iT_i^T\)。令 \(h_*=3K/2-1\)。各行的 \((T_iT_i^T+M_iM_i^T)/4\) 为标量阵，对比、常数两列标量分别为
\[
\begin{array}{c|c|c}
0& h_*+4(1+(K-1)P)+2KP &h_*+4\\
1& h_*+2K &h_*+2K\\
2,3& h_*+P-1+KP &h_*+P^2-1
\end{array}
\]
例如第 0 组中 \(T_0T_0^T/4\) 的标量为 \(1+4(1-u)^2+(K/2-2)(1-2u)^2+(K/2)(1+2u)^2\)，线性项相消；再加 \(K/2+2Ku^2\) 即得表中结果。

[整数乘法记录](../checks/quarters.json)的完整矩阵只测了 \((K,P)=(8,5),(16,5),(8,13),(8,17)\)，即 320、640、832、1088 阶；交叉项与上述 Gram 公式误差都为零，没有一例满足 \(CC^T=8KP I\)。\(K=8,16,32,64,128,256\) 六例是因子级检验，另有 35 组纯整数谱差检查。

## 整数提升

当 \(32\mid K\) 且 \(P=1+K+32KD\) 时，`lift` 核验谱差的 \(32K\) 整除性以及中点余项的模 \(32K\) 条件。接下来的[非负整数表](ledger.md)直接从这一谱表推导，不需要假设所有通过筛选的候选都可实现。

相关代码：[quarters.py](../checks/quarters.py)、[midpoint.py](../checks/midpoint.py)、[split.py](../checks/split.py)、[QuarterTable.lean](../lean/QuarterTable.lean)。
