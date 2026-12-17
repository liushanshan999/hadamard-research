# 删行后净增一行：用奇分母把四次根改为平方根

2026-12-15 · 工作证明。比较基准是 [Jeffery Kline, v1.0.0, Theorem 3 及 “Deleting a few rows does not help”](https://github.com/jeff-kline/partial-hadamard-two-thirds/blob/e7fc2565baf79fc827ea74ef0087ca597c012736/paper/main.tex)。沿用他的分解、好列、奇偶与最后的维数论证。替换的是好列上局部符号函数的分类，用二次剩余码的经典平方根界思想，下面从头证明所需版本。**不把经典界、Kline 的缺行估计或极大性据为新结果。**

**目标命题。** 对 Kline 上述定理的同一批 \(n\equiv4\pmod8\) 的矩阵，设第一素数为 \(P\equiv1\pmod4\)，\(t=4P\)。对充分大的 \(n\)，任删
\[
                         0\le k\le\lfloor\sqrt P\rfloor
\]
行，不能加入互相正交且正交于保留行的 \(k+1\) 条符号行。Kline 原条件为 \(k\le P^{1/4}/4\)。在 \(P\ge n^{1/3}(\log n)^{-\epsilon}\) 的参数下，净增一行须删去严格多于 \(n^{1/6}(\log n)^{-\epsilon/2}\) 行。这里只要求构造、极大性成立且 \(P\ge100\)。此结果不会使完整 Hadamard 猜想成立或不成立。

## 1. 一个局部整性引理

设 \(A\subset\mathbb F_P\)，\(a=|A|<\sqrt P\)。二次特征记为 \(\chi\)，\(\chi(0)=0\)，定义对称矩阵 \(U_{xy}=\chi(x-y)\)。有 \(U{\bf1}=0,\ U^2=PI-J\)：异行相关为 \(-1\)，可用分式线性换元直接求和。

**引理 1。** 假设 \(c,u_i\)（\(i\in A\)）全是奇分母有理数，且
\[
                 c+\sum_{i\in A}u_i\chi(x-i)\in\mathbb Z
                 \qquad(x\notin A).                               \tag{1}
\]
则 \(c,u_i\) 全为整数。

**证明。** 若最小正公分母 \(D>1\)，取奇素数 \(\ell\mid D\)。把 \(Dc,Du_i\) 模 \(\ell\) 化为 \(b,\alpha_i\)，把 \(\alpha\) 在 \(A\) 外补零；它们不全为零。由 (1)，向量
\[
                         \beta=U\alpha+b{\bf1}
\]
也支撑在 \(A\) 上。若 \(\alpha=0\)，因 \(A\) 非全集得 \(b=0\)，矛盾。

**情形 \(\ell=P\)。** 此时 \(\chi(x-i)\equiv(x-i)^d\)，其中 \(d=(P-1)/2\)。多项式 \(b+\sum_i\alpha_i(X-i)^d\) 在 \(P-a>d\) 个点为零，故恒零。取最高的 \(a\) 个系数（\(a\le d\)，不涉及常数），由 \(\binom dj\ne0\pmod P\) 得 \(\sum_i\alpha_i i^j=0\ (0\le j<a)\)。Vandermonde 可逆，矛盾。

**情形 \(\ell\ne P\)。** 在 \(\mathbb F_\ell\) 的至多二次扩张中选 \(\tau^2=P\)。由 \(U^2=PI-J\)，
\[
 v=\beta+\tau\alpha,\qquad Uv=\tau v-(\textstyle\sum_i\alpha_i+\tau b){\bf1}.
\]
对 \(\tau\) 的两个取值至少一个给出 \(v\ne0\)，因为 \(2\tau\ne0\)。以下证明任何满足 \(Uv=\tau v+c'{\bf1}\) 的非零向量都至少有 \(\sqrt P\) 个非零坐标。

若 \(\sigma=\sum_x v(x)\ne0\)，取非平方元 \(\eta\)。任给 \(a_0\in\mathbb F_P\)，定义 \(w(x)=v((x-a_0)/\eta)\)。于是 \(Uw=-\tau w-c'{\bf1}\)，且 \(\sum w=\sigma\)。用普通双线性点积，由 \(U^T=U\) 得
\[
 2\tau\langle v,w\rangle=-2c'\sigma,\qquad
                    Pc'=-\tau\sigma.
\]
所以 \(\langle v,w\rangle=\sigma^2/P\ne0\)。若 \(S=\operatorname{supp}v\)，对每个 \(a_0\) 有 \(S\cap(a_0+\eta S)\ne\varnothing\)，即 \(S-\eta S=\mathbb F_P\)，故 \(|S|^2\ge P\)。

若 \(\sigma=0\)，则 \(c'=0\)。平移使 \(v(0)\ne0\)，令 \(f(0)=0,\ f(x)=\chi(x)v(1/x)\ (x\ne0)\)。对 \(y\ne0\) 用 \(z=1/x\) 换元：
\[
 (Uf)(y)=\sum_{z\ne0}\chi(yz-1)v(z)
         =\chi(y)(Uv)(1/y)-v(0)=\tau f(y)-v(0).
\]
在 \(y=0\) 处左端为 \(\sum_{z\ne0}v(z)=-v(0)\)，同一等式成立。又 \(\sum f=(Uv)(0)=\tau v(0)\ne0\)。可应用上一段，而 \(f\) 的支撑比 \(v\) 少一个点。这也矛盾，故引理得证。上述论证用到 \(\chi(-1)=1\)，没有假设 \(\ell\) 是模 \(P\) 的二次剩余。

**引理 2。** 若 \(a\le\sqrt P-2\) 且 (1) 的值均为符号，则 \(c,u_i\) 中恰有一个为 \(\pm1\)，其他为零。

**证明。** 令 \(E=c^2+\sum u_i^2\)，由引理 1 它是正整数。对全部 \(x\) 求平方和为 \(PE-(\sum u_i)^2\)。每个删去的位置 \(x\in A\) 至多贡献 \(aE\)，因为其中一项特征为零。故
\[
                    P-a\ \ge\ (P-a-a^2)E .
\]
若 \(E\ge2\)，用整数性可得 \(|c|+\sum |u_i|\le E\)，所以 \((\sum u_i)^2\) 和每个删点的平方值均不超过 \(E^2\)。再次代入得
\[
  PE/2\le P(E-1)\le(a+1)E^2-a,\qquad
  P\le 2(a+1)E.
\]
但 \(P\ge(a+2)^2\)，使 \(P-a-a^2\ge3a+4>2(a+1)\)。与第一个上界 \(E\le(P-a)/(P-a-a^2)\) 矛盾。证毕。

## 2. 对原矩阵的应用

令 \(B\) 为 Kline 的极大部分矩阵。它有 \(n-s\) 行，方核 \(S\) 分成 \(t\) 阶小块，\(s=s_0+s_1\le 2n/t\)（两个特殊方向上 Gram 非负）。由[两方向论证](obstruction.md)，任意实零向量 \(z\in\ker B\) 在方核中每段固定 Walsh 坐标、遍历 \(\mathbb F_P\) 的 \(P\) 个位置上为常数。以下称这样的一段为一条带。

删去 \(1\le k\le\lfloor\sqrt P\rfloor\) 行 \(r_i\)。某块列上，若与每个被删行相遇的小块都是 \(F_a\otimes U\pm F_b\otimes I\) 型（允许整体变号和左乘 \(R\)），称这块列上的坐标为好列。其余坐标连同追加列共 \(b\) 个。对归一化的四个 Walsh 常方向 \(e_j=f_j\otimes{\bf1}/\sqrt t\)，每个块行由 Gram 恒等式满足
\[
 \sum_{j=0}^3\sum_\beta\|S_{a\beta}^Te_j\|^2
 =4n-ts\le (2+4/(t+2))n .
\]
最后一步因 \(s_j\ge h,\ th+s=n\)。每个非上述类型的小块在某一方向的特征值绝对值至少为 \(t-8\)。于是
\[
 \frac bn\le\frac1{2P}+\left(\frac12+\frac1{t+2}\right)\frac{kP}{(P-2)^2}
 \le\frac1{2P}+\frac{3k}{5P},
\]
因为 \((1/2+1/402)(50/49)^2<3/5\)。故
\[
 (k+1)b/n\le 3/5+11/(10\sqrt P)+1/(2P)<1,\qquad
 kb/n+k/P\le 3/5+3/(2\sqrt P)<1 .
\]
特别地存在好列。

任取与保留行正交的符号行 \(x\)。分解
\[
      x=\sum_i c_i r_i+z,\qquad c_i=\langle x,r_i\rangle/n,\quad z\in\ker B.
\]
取一条保留行 \(e\)。因 \((x-e)\cdot(r_i-e)\equiv0\bmod4\)，故 \(4\mid\langle x,r_i\rangle\)。由 \(n\equiv4\bmod8\)，全部 \(c_i\) 及 \(z\) 的坐标分母均为奇数，且 \(z\) 的坐标模 2 全等于 \(1-\sum_i c_i\)。

在每条好带上，除了至多 \(k\) 个被删行的例外位置，\(x\) 为式 (1) 的形式：常数 \(c\) 是 \(z\) 在该带的值，其余系数 \(u_p\) 为合并相同位置后的带符号 \(c_i\) 之和。把所有例外位置都放进 \(A\)，包括合并后系数为零的位置。因素数 \(P\) 不是平方数，\(a\le k<\sqrt P\)，引理 1 给出整性。以下使用额外的投影条件，免去引理 2 中的两个单位损失。

正交投影给出 \(\sum_i c_i^2\le1\)，故 \(\sum_p|u_p|\le\sum_i|c_i|\le\sqrt k\)。写 \(F(q)=c+\sum_pu_p\chi(q-p)\)。利用特征和为零，在 \(A\) 外取平均得
\[
 |c|\le1+\frac{a\sqrt k}{P-a}\le1+\frac{P^{-1/4}}{1-P^{-1/2}}<2 .
\]
因此 \(|c|\le1\)。在任一外点取模 2，\(E=c^2+\sum u_p^2\equiv c+\sum u_p\equiv1\pmod2\)。又
\[
 P(E-1)=\sum_{q\in A}(F(q)^2-1)+(\sum u_p)^2
 \le a((1+\sqrt k)^2-1)+k\le P+2P^{3/4}+\sqrt P<2P.
\]
故 \(E=1\)。由 \(z\) 的坐标模 2 恒定，要么所有好带上的 \(c\) 为 0，要么所有好带均取 \(\pm1\)。

后一种情形下每条好带的合并系数均为零。记 \(y=\sum c_i r_i\)，\(I_p\) 为该带上例外位置为 \(p\) 的被删行集合。在坐标 \(p\)，其余各组合并后贡献均为零，所以 \(y(p)=\sum_{i\in I_p}\pm c_i\)。这些组互斥，每条带上有
\[
      \sum_p y(p)^2\le\sum_p |I_p|\sum_{i\in I_p}c_i^2\le k\sum_i c_i^2 .
\]
好带至多 \(n/P\) 条，每个坏列单独损失至多 \(k\sum c_i^2\)。故
\[
       n\sum_i c_i^2=\|y\|^2\le(kb+kn/P)\sum_i c_i^2.
\]
所以所有 \(c_i=0\)，即 \(x=z\)，违反极大性。

故每条替换行在好列上都属于 \(k\) 条被删行在好列上的线性包。如果有 \(k+1\) 条互相正交的替换行，任意系数 \(d_i\) 的组合在全部列上的平方范数为 \(n\sum d_i^2\)，限制到好列损失至多 \((k+1)b\sum d_i^2\)。因 \((k+1)b<n\)，它们在好列上仍线性无关，矛盾。\(k=0\) 就是极大性。证毕。

## 3. 核验范围

[RepairBounds.lean](../lean/RepairBounds.lean) 验证从两个能量估计得 \(E=1\)，以及从坏列计数得两项严格不等式。整性引理、能量估计的来源和矩阵解释仍为手证。经典二次剩余码的平方根界是背景，核心用途是把一个奇分母有理数的插值问题同时约化到所有奇特征，并对特征 \(P\) 单独处理。尚未认定这一应用的优先权。

[第一轮审读](repair-review.md)核查的是首版 \(\sqrt P/4\)；[第二轮审读](repair-review-v2.md)复核了 \(\sqrt P-2\) 并给出本节的平方根端点。原独立引理 2 只断言较小范围。[整数实验](../checks/local_rank.py)对局部引理的矩阵检验见[记录](../checks/local_rank.json)，不代替一般论证。
