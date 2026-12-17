# Turyn 输入中唯一补全的相对下密度

2026-12-16。记
\[
 \mathcal Q_X=\{q\le X:q\text{ 为素数},\ q\equiv1\pmod4\},\qquad
 D=|\mathcal Q_X|,\qquad n=n(q)=\frac{q+1}{2}.
\]
以下比例均以 \(D\) 为分母，期望、概率均取 \(\mathcal Q_X\) 上的均匀分布。
以 \(P^+(n)\) 表示最大素因子，以 \(H(n)\) 表示乘 2 在
\(\{\{x,-x\}:0\ne x\in\mathbb Z/n\mathbb Z\}\) 上的轨道数。所有对数取自然底。

**定理。** 对每个固定实数 \(B>0\)，有
\[
 \Pr\{H(n)>(\log X)^B\}=1-o(1)
 \quad\text{且}\quad
 \liminf_{X\to\infty}
 \Pr\{P^+(n)>\sqrt X,\ H(n)>(\log X)^B\}
 \ \ge\ c_0:=\frac{25-\sqrt{17}}{38}\approx0.54939. \tag{1}
\]
这里给出下界，未确定实际极限。

**对四块的含义。** 令 \(\delta_0\) 为原点指示函数。在[重复前行的刚性定理](twin-rigidity.md)中，
经典 Turyn 构造给出长度 \(n\) 的反射对称行 \(A\)，以及相应的精确互补组
\((A,A,\delta_0+F,\delta_0-F)\)，其中 \(F\) 偶对称、原点为零、其余取 \(\pm1\)。
对这个固定输入，按[反射补全的模 16 计数](reflection-pair.md)规范化后，恰有
\(2^{H(n)-1}\) 对无序模 16 候选。若 \(p=P^+(n)>\sqrt X\)，则 \(p^2>q\)。
因 \(p^2\) 为奇数而 \(q+1\) 为偶数，有 \(p^2>q+1=2n\)。故 \(n=mp\) 满足 \(p>2m\)，
刚性定理保证精确补全恰有一对。

因而对每个固定的 \(B>0\)，相对下密度至少为 \(c_0\) 的这批参数同时有唯一精确补全和
超过 \(2^{(\log n)^B-1}\) 对模 16 候选。取 \(B>1\) 即可超过关于 \(n\) 的任意固定次幂。
这只比较候选数和精确解数，不给出算法运行时间下界。分母只计上述素数参数，不能据此推断所有 Hadamard 阶数中的比例。

## 1. 等差数列中的计数

写 \(\varphi\) 为 Euler 函数，\(\pi(t;k,b)\) 计不超过 \(t\)、模 \(k\) 同余于 \(b\) 的素数，
\(\operatorname{Li}(t)=\int_2^t du/\log u\)。对奇正整数 \(h\)，令 \(D_h\) 计 \(\mathcal Q_X\) 中满足 \(h\mid n\) 的素数。
因为 \(n\) 为奇数，\(h\mid n\) 等价于 \(q\equiv 2h-1\pmod{4h}\)，且 \((2h-1,4h)=1\)。所以
\[
 D_h=\pi(X;4h,2h-1),\qquad \varphi(4h)=2\varphi(h).
\]

**Bombieri–Vinogradov 定理。** 采用 Enrico Bombieri 的
[《Le grand crible dans la théorie analytique des nombres》§7，Théorème 17，印刷页 57，PDF 第 58 页](https://www.numdam.org/item/AST_1987__18__1_0.pdf#page=58)，
Astérisque 18（1974，1987 增订版）。令
\(\psi(t;k,b)=\sum_{j\le t,\ j\equiv b\bmod k}\Lambda(j)\)，其中 \(\Lambda(r^j)=\log r\) 对素数 \(r\)、\(j\ge1\) 成立，在其他整数上为零。
对任意固定 \(A_0>0\)，可取 \(C=24A_0+46\)，使
\[
 \sum_{k\le\sqrt X/(\log X)^C}
 \max_{t\le X}\max_{(b,k)=1}
 \left|\psi(t;k,b)-\frac{t}{\varphi(k)}\right|
 \ll_{A_0}\frac{X}{(\log X)^{A_0}}.
\]
取 \(A_0=4,\ C=142\)。每个模数去掉二次及以上素幂的代价至多
\(O(\sqrt X\log^2 X)\)，因为每个指数至多有 \(\sqrt X\) 个底数，指数至多 \(\log X/\log 2\)。
求和后代价为 \(O(X/\log^{140}X)\)。用 \(1/\log t\) 分部求和时，
端点权重与 \(\int_2^X dt/(t\log^2 t)\) 均有界，主项的下端点误差每个模数为 \(O(1)\)。因此
\[
 Y=\frac{\sqrt X}{4(\log X)^{142}},\qquad
 D_h=\frac{\operatorname{Li}(X)}{2\varphi(h)}+E_h,\qquad
 \sum_{\substack{h\le Y\\h\ {\rm odd}}}|E_h|\ll\frac X{\log^4 X}. \tag{2}
\]
特别地 \(D=D_1=\operatorname{Li}(X)/2+O(X/\log^4 X)\sim X/(2\log X)\)。

**Brun–Titchmarsh 不等式。** H. L. Montgomery 与 R. C. Vaughan，
[《The large sieve》，Theorem 2，式 (1.10)，印刷页 121，PDF 第 3 页](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)，
Mathematika 20（1973），119–134。对 \(x,y>0\) 及互素正整数 \(k,b\)，若 \(y>k\)，则
\[
 \pi(x+y;k,b)-\pi(x;k,b)<\frac{2y}{\varphi(k)\log(y/k)}.
\]
取 \(x=1,\ y=X,\ k=4h,\ b=2h-1\)。对充分大的 \(X\) 及 \(h\le\sqrt X\)，有
\(\log(X/(4h))\ge\frac12\log X-\log4\)，故对所有这样的奇数 \(h\) 一致地有
\[
 D_h\ll\frac{X}{\varphi(h)\log X}. \tag{3}
\]

后文 \(r,s,\ell\) 均表示奇素数。上述第一个定理取单个固定模数 \(k\)，给出
\(\pi(z;k,b)=\operatorname{Li}(z)/\varphi(k)+O_k(z/\log^4 z)\)（\((b,k)=1\)）。
因此分部求和得
\[
 \sum_{r\le z}\frac{\log r}{r-1}=\log z+O(1),\qquad
 \sum_{r\le z}\frac{(\log r)^2}{r-1}=\tfrac12(\log z)^2+O(1),\qquad
 \sum_{\substack{r\le z\\r\equiv1\bmod\ell}}\frac{1}{r-1}
 =\frac{\log\log z}{\ell-1}+O_\ell(1). \tag{4}
\]
确实，分母换成 \(r\) 的代价由收敛级数 \(\sum_{j\ge2}\log^2 j/j^2\) 控制。
三个主积分的被积函数依次为 \(1/t,\ (\log t)/t,\ 1/((\ell-1)t\log t)\)。
分部求和后，误差的端点项有界，误差积分的被积函数在无穷远处均至多为常数倍的 \(1/(t\log^2 t)\)。

## 2. 大素因子贡献的平均权重

记 \(I=\mathbf1_{\{P^+(n)>\sqrt X\}}\)，\(\delta_X=\mathbb E I\)，
\(L=I\log P^+(n)/\log X\)。先证
\[
 \mathbb E L=\tfrac12+o(1). \tag{5}
\]
由于 \(\log n=\log q+O(1)\)，固定模 4 的素数定理给出
\(\sum_{q\in\mathcal Q_X}\log n=X/2+o(X)\)。
将每个 \(\log n\) 写为 \(\sum_{r^j\mid n,\ j\ge1}\log r\)。
由 (2)、(4)，底数 \(r\le Y\) 的首次贡献为
\[
 \sum_{r\le Y}D_r\log r
 =\frac{\operatorname{Li}(X)}2\big(\log Y+O(1)\big)
   +O(X/\log^3 X)=X/4+o(X).
\]
而 \(Y<r\le\sqrt X\) 的首次贡献由 (3)、(4) 至多为
\[
 O\!\left(\frac X{\log X}
   \sum_{Y<r\le\sqrt X}\frac{\log r}{r-1}\right)
 =O\!\left(\frac{X\log\log X}{\log X}\right).
\]
高次幂 \(j\ge2\) 且 \(r^j\le\sqrt X\) 的贡献由 (3) 至多为 \(O(X/\log X)\)，因为
\(\sum_r\sum_{j\ge2}\log r/\varphi(r^j)=\sum_r\log r/(r-1)^2<\infty\)。
对 \(r^j>\sqrt X,\ j\ge2\)，直接数 \(n\le X\) 的倍数得到上界
\(X\sum_{r^j>\sqrt X,\ j\ge2}\log r/r^j=o(X)\)，这是收敛级数的尾和。
余下的 \(r>\sqrt X\) 在每个 \(n\le X\) 中至多有一个且只出现一次。
因此 \(D\log X\cdot\mathbb E L=X/4+o(X)\)，即 (5)。

## 3. 用二阶矩提高比例下界

仅用 \(L\le I\) 可得相对下密度至少 \(1/2\)。要提高下界，固定 \(0<\theta<1/4\)，考察
\[
 W=\sum_{r\le X^\theta} w_r\mathbf1_{\{r\mid n\}},\qquad
 w_r=\frac{\log r}{\log X}.
\]
这里每个素因子只计一次。由 (2)、(4)，
\[
 \mathbb EW=\theta+o(1),\qquad
 \mathbb EW^2
 =\sum_{r\le X^\theta}\frac{w_r^2}{r-1}
 +\sum_{\substack{r,s\le X^\theta\\r\ne s}}\frac{w_rw_s}{(r-1)(s-1)}
 +o(1)=\tfrac32\theta^2+o(1).
\]
具体地说，异素数项用 \(D_{rs}\)，其中 \(rs\le X^{2\theta}\le Y\) 对充分大的 \(X\) 成立。
每个模数至多对应两个有序对，各项权重有界，故 (2) 的总误差除以 \(D\) 后为 \(O(1/\log^3 X)\)。
主项中的 \(\operatorname{Li}(X)/(2D)=1+O(1/\log^3 X)\)。
对角项趋于 \(\theta^2/2\)，异素数项等于 \((\sum w_r/(r-1))^2\) 扣去
\(\sum w_r^2/(r-1)^2=O(1/\log^2 X)\)。由此 \(\operatorname{Var}W=\theta^2/2+o(1)\)。

当 \(I=1\) 时，大素因子和计入 \(W\) 的各素因子之积整除 \(n\)，故 \(L\le I(1-W)\) 总成立。
由 Cauchy–Schwarz 不等式，
\[
 \mathbb E[IW]=\delta_X\mathbb EW+\operatorname{Cov}(I,W)
 \ge\delta_X\mathbb EW-\sqrt{\delta_X(1-\delta_X)\operatorname{Var}W}.
\]
将此式代入 \(\mathbb E L\le\delta_X-\mathbb E[IW]\)，再用 (5)，得
\[
 \tfrac12
 \le \delta_X(1-\theta)+\theta\sqrt{\delta_X(1-\delta_X)/2}+o(1).
\]
先沿子列令 \(\delta_X\to\delta_*=\liminf_{X\to\infty}\delta_X\)，再令 \(\theta\uparrow1/4\)，得
\[
 3\delta_*+\sqrt{\delta_*(1-\delta_*)/2}\ge2.
\]
若 \(\delta_*<2/3\)，移项后两边均非负，平方得到
\(19\delta_*^2-25\delta_*+8\le0\)，故 \(\delta_*\ge c_0\)。
若 \(\delta_*\ge2/3\)，同一下界自然成立。

## 4. 倍乘轨道数

固定奇素数 \(\ell\)，令
\[
 \mathcal R_\ell=\{r\le X^{1/5}:r\text{ 为素数},\ r\equiv1\pmod\ell\},\quad
 N_\ell=\sum_{r\in\mathcal R_\ell}\mathbf1_{\{r\mid n\}},\qquad
 \mu_\ell=\sum_{r\in\mathcal R_\ell}\frac1{r-1}
 =\frac{\log\log X}{\ell-1}+O_\ell(1).
\]
最后一步来自 (4)。因 \(r,s\in\mathcal R_\ell\) 时 \(rs\le X^{2/5}\le Y\) 对充分大的 \(X\) 成立，
与第 3 节相同的计数给出
\[
 \begin{aligned}
 \mathbb E N_\ell
 &=\mu_\ell+O\!\left(\frac{1+\mu_\ell}{\log^3 X}\right),\\
 \mathbb E[N_\ell(N_\ell-1)]
 &=\mu_\ell^2-\sum_{r\in\mathcal R_\ell}\frac1{(r-1)^2}
 +O\!\left(\frac{1+\mu_\ell^2}{\log^3 X}\right).
 \end{aligned}
\]
因此 \(\operatorname{Var}N_\ell=O_\ell(\log\log X)\)。由 Chebyshev 不等式，偏差超过
\((\log\log X)^{2/3}\) 的概率趋于零。对任意预先固定的有限奇素数集 \(S\)，除去 \(o(D)\) 个参数，
同时对每个 \(\ell\in S\) 都有
\[
 N_\ell=\left(\frac1{\ell-1}+o(1)\right)\log\log X. \tag{6}
\]

令 \(d=\operatorname{ord}_n(2)\)。由中国剩余定理和 Euler 定理，
\[
 d\mid\operatorname{lcm}_{r^b\parallel n}\varphi(r^b),\qquad
 \varphi(n)=\prod_{r^b\parallel n}\varphi(r^b).
\]
对每个 \(\ell\)，上式的最小公倍数只取各项 \(\ell\) 进赋值的最大值，乘积则取和。
被 \(N_\ell\) 计入的每一项赋值至少为 1，扣除最大值至多丢掉其中一项。因此
\[
 v_\ell(\varphi(n)/d)\ge N_\ell-1.
\]
加法阶恰为 \(n\) 的点构成 \(\varphi(n)/2\) 个反射点对，每条乘 2 轨道长度至多为 \(d\)。
不同 \(\ell\) 给出的素幂整除条件可相乘，故由 (6)
\[
 \log H(n)\ge\log\frac{\varphi(n)}{2d}
 \ge-\log2+\sum_{\ell\in S}(N_\ell-1)\log\ell
 =\left(\sum_{\ell\in S}\frac{\log\ell}{\ell-1}+o(1)\right)\log\log X.
\]
由 (4) 第一式，先取有限集 \(S\) 使括号内的常数大于 \(B+1\)，再令 \(X\to\infty\)，即得
\(H(n)>(\log X)^B\) 的概率趋于 1。与第 3 节的事件相交至多损失 \(o(1)\) 的比例，证毕。

此处使用的是上述两项经典解析数论定理。相对下密度与轨道数的推导为手证，未在 Lean 中形式化。

## 5. 按实际坐标计数的前行总数

固定 \(B>0\)。令 \(T_B(X)\) 计符合以下条件的不同 \((n,A)\)：

* \(q=2n-1\le X\) 为素数且 \(q\equiv1\bmod4\)，\(P^+(n)>\sqrt X\)，\(H(n)>(\log X)^B\)；
* \(A\) 为固定一次域与非平方元选择后，改变阶 \(n\) 生成元得到的经典前行。

**推论。** 每个被计入的输入都有恰一对精确补全，以及多于 \(2^{(\log n)^B-1}\) 对模 16 候选，而且
\[
 \liminf_{X\to\infty}\frac{\log X}{X^2}T_B(X)
 \ \ge\ \frac{c_0-1+\log 2}{16}
 \ >\ 0.01515. \tag{7}
\]
这是同一组经典构造中按坐标区分的输入数，允许不同输入由乘子互相重排。它不对不等价矩阵数作下界。

**证明。** 对任意固定 \(0<\alpha<\beta\le1\)，只在 \(\alpha X<q\le\beta X\) 内取平均，
第 1 至 4 节仍给出 (1) 的下界，两个门槛继续用同一个 \(X\)。
具体地，(2) 的主项换成 \((\operatorname{Li}(\beta X)-\operatorname{Li}(\alpha X))/(2\varphi(h))\)，
误差由原定理中的 \(\max_{t\le X}\) 控制，(3) 原样可用；分母
\(D_{\alpha,\beta}\sim(\beta-\alpha)X/(2\log X)\)。
第 2 节的两个对数权重主项都乘 \(\beta-\alpha\)，故 \(\mathbb E L\to1/2\)；
第 3、4 节的矩主项中该比例与分母相消。

令 \(I_*\) 为两个门槛同时成立的指示函数。在此区间，
\[
 0\le 1-\frac{\varphi(n)}n\le\sum_{r\mid n,\ r\ {\rm prime}}\frac1r.
\]
对 \(r\le Y\) 用 (2) 求均值；\(r>Y\) 的尾和逐项对每个 \(n\) 至多为 \(\log_2 X/Y=o(1)\)。
于是
\[
 \mathbb E \left(1-\frac{\varphi(n)}n\right)
 \le\sum_{r\ {\rm odd\ prime}}\frac1{r(r-1)}+o(1)
 \le\sum_{j\ge1}\left(\frac1{2j}-\frac1{2j+1}\right)+o(1)
 =1-\log2+o(1).
\]
因此 \(\liminf\mathbb E[I_*\varphi(n)/n]\ge c_0-1+\log2\)，不需要独立性假设。
由[精确乘子群定理 E](twin-multipliers.md)，每个入选素数贡献 \(\varphi(n)/2\) 条不同前行。
用 \(n\ge\alpha X/2\)，该区间对 (7) 左侧的贡献下界为
\(\alpha(\beta-\alpha)(c_0-1+\log2)/8\)。
先取 \([0,1]\) 的固定等分，舍弃第一小段，再对其余各段的下极限求和。
最后令等分数趋于无穷，左端点和趋于 \(\int_0^1 x\,dx=1/2\)，得到 (7)。
