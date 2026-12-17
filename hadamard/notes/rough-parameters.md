# 具有多个大素因子的 Turyn 参数

2026-12-17。记 \(P^-(n)\) 为最小素因子，\(\omega(n)\) 为不同素因子个数，
\(\Omega(n)\) 则计入重数。以下对数均为自然对数。

**命题。** 固定任意整数 \(\ell\ge2\)，令 \(c_\ell=1/(100(\ell-1))\)。
对每个充分大的实数 \(x\)，至少有 \(\gg_\ell x/(\log x)^2\) 个不同素数 \(q\) 满足
\[
 \frac x2<q\le x,\qquad q\equiv1\pmod4,\qquad n=\frac{q+1}{2}\ \text{平方自由},
 \qquad \ell\le\omega(n)\le\ell+3,\qquad P^-(n)>x^{c_\ell}.
\]
更确切地，\(n\) 恰有 \(\ell-1\) 个素因子落在 \((x^{c_\ell},x^{2c_\ell}]\)，
其余一至四个素因子都至少为 \(x^{1/5}\)。

例如 \(\ell=3\) 时，\(3\le\omega(n)\le6\)，最小两个素因子都在
\((x^{1/200},x^{1/100}]\)。这些长度可以同时用于[全部真商压缩](proper-compressions.md)
和[有界素因子数的 Turyn 刚性](turyn-bounded.md)。命题没有指定 \(\omega(n)\) 在给定区间中
究竟取哪一个值，也不要求猜想中的素数对存在。

## 1. 预先选出的素因子

记 \(r=\ell-1,\ c=c_\ell\)，令 \(\mathcal B\) 为从 \((x^c,x^{2c}]\) 中选取
\(r\) 个不同素数所得的全部乘积，每个乘积只计一次。对 \(B\in\mathcal B\) 有
\[
 x^{1/100}<B\le x^{1/50},\qquad
 X_B=\frac{1}{\varphi(4B)}\int_{x/2}^x\frac{dt}{\log t}.
\]
这里 \(\varphi\) 为 Euler 函数。由 Mertens 公式，
\(\sum_{x^c<p\le x^{2c}}1/(p-1)=\log 2+o(1)\)。取 \(r\) 次幂时，
含重复素数的项总和为 \(o_\ell(1)\)，因为 \(\sum_{p>x^c}(p-1)^{-2}=o(1)\)。
对互异部分除以 \(r!\)，再用积分在 \(x\to\infty\) 时等价于 \(x/(2\log x)\)，得
\[
 \sum_{B\in\mathcal B}\frac1{\varphi(B)}
     =\frac{(\log 2)^r}{r!}+o_\ell(1),\qquad
 \sum_{B\in\mathcal B}X_B\sim\frac{(\log 2)^r}{4r!}\frac{x}{\log x}.       \tag{1}
\]

## 2. 平均分布误差

对 \(1\le m\le x\) 置 \(v_B(m)=1\) 当且仅当 \(m\) 为奇数且
\(q=2Bm-1\) 为 \((x/2,x]\) 中的素数，其余取零。记
\(A_B(d)=\sum_{m\le x,\ d\mid m}v_B(m)\)。若 \(d\) 偶则 \(A_B(d)=0\)。
若 \(d\) 奇，\(A_B(d)\) 恰好计算下列模 \(4Bd\) 的一个既约剩余类中的素数
\[
                      q\equiv1\pmod4,\qquad q\equiv-1\pmod{Bd}.
\]
事实上 \(m=(q+1)/(2B)\)，而 \(Bd\) 为奇数，所以这两个同余同时保证 \(m\) 是 \(d\) 的奇倍数。
这个描述也适用于 \((B,d)>1\)。

定义非负完全乘性函数 \(g_B\)，在素数处取值
\[
 g_B(2)=0,\qquad
 g_B(p)=
 \begin{cases}
    1 & p\mid B,\\
    p/(p-1)& p\nmid B,\ p>2 .
 \end{cases}
\]
对奇平方自由 \(d\)，有 \(g_B(d)/d=\varphi(4B)/\varphi(4Bd)\)，
因为 \(p\mid B\) 时模数再乘 \(p\) 使 \(\varphi\) 乘 \(p\)。
取 \(\theta=9/20\)，记
\[
 R_B=\sum_{d\le x^\theta}\mu^2(d)
       \left|A_B(d)-\frac{g_B(d)}d X_B\right|,
\]
其中 \(\mu\) 为 Möbius 函数。对充分大的 \(x\)，有
\[
                 4Bd\le4x^{47/100}<\sqrt{x}/(\log x)^{2518}.
\]
一个固定模数 \(D=4Bd\) 所含大于 \(x^c\) 的不同素因子不超过 \(100r\) 个，
因为 \(D<x\)。故最多有 \(\binom{100r}{r}\) 种选择 \(B\)，选定后 \(d\) 唯一。
在文末 [BV] 的定理 17 中取 \(A=103,\ C=24A+46=2518\)。写
\(\psi(t;D,b)=\sum_{j\le t,\ j\equiv b\bmod D}\Lambda(j)\)，其中 \(\Lambda\) 是 von Mangoldt 函数。则
\[
 \sum_{D\le4x^{47/100}}\max_{t\le x}\max_{(b,D)=1}
 \left|\psi(t;D,b)-\frac{t}{\varphi(D)}\right|
 \ll \frac{x}{(\log x)^{103}}.
\]
每个模数去掉二次及以上素幂的代价为 \(O(\sqrt{x}\log^2 x)\)，因为每个指数至多有
\(\sqrt{x}\) 个底数，指数个数为 \(O(\log x)\)，每个权重至多为 \(\log x\)。
求和后代价为 \(O(x^{97/100}\log^2 x)=o(x/(\log x)^{103})\)。
在 \((x/2,x]\) 上用 \(1/\log t\) 分部求和，端点权重及导数绝对值的积分均有界，
主项恰好变成 \(\varphi(D)^{-1}\int_{x/2}^x dt/\log t\)。这一步也见
[等差数列计数](twin-density.md)第 1 节。用每个模数的最大既约类误差控制上述剩余类，再按重数相加，得到
\[
                      \sum_{B\in\mathcal B}R_B\ll_\ell\frac{x}{(\log x)^{103}}.   \tag{2}
\]
保留满足 \(R_B\le X_B/(\log x)^{100}\) 的 \(B\)，称其为合格乘积。
由 (2)，被舍弃的 \(X_B\) 总和至多为 \(O_\ell(x/(\log x)^3)\)，故 (1) 的主项仍在。
这里仅用了对模数平均的定理。

## 3. 一维线性筛

每个 \(g_B(p)<p\)。对奇素数 \(p\)，将 \(1-g_B(p)/p\) 与 \(1-1/p\) 相除，
得到 \(1\)（\(p\mid B\)）或 \(1-1/(p-1)^2\)（\(p\nmid B\)）。后者的全乘积收敛到正数，
从 \(p\ge w\) 起的尾部为 \(1+O(1/w)\)。素数 2 的修正因子为 2。
由 Mertens 乘积公式，对全部 \(z>w\ge2\) 一致地有
\[
 \prod_{w\le p<z}\left(1-\frac{g_B(p)}p\right)^{-1}
 \le\left(1+O\!\left(\frac1{\log w}\right)\right)\frac{\log z}{\log w},
 \qquad
 \prod_{p<z}\left(1-\frac{g_B(p)}p\right)\asymp\frac1{\log z}.
\]
因此合格乘积满足 [MZ] 定义 2.4 的两个条件，常数对 \(B\) 一致，且 \(X_B\ge1\)。
取 \(z=x^{1/5}\)，令 \(P(z)=\prod_{p<z}p\)。此时
\[
 s=\frac{\log(x^\theta)}{\log z}=\frac94,\qquad
 f(s)=\frac{2e^\gamma}{s}\log(s-1)>0
\]
（\(\gamma\) 为 Euler 常数）。应用 [MZ] 式 (2.5) 与引理 2.5，得
\[
 \sum_{\substack{m\le x\\(m,P(z))=1}}v_B(m)
 \ \ge\ \bigl(f(s)+O((\log x)^{-1/6})\bigr)
 X_B\prod_{p<z}\left(1-\frac{g_B(p)}p\right)
 \ \gg\ \frac{X_B}{\log x}.
\]
对合格 \(B\) 求和，利用 (1)、(2) 得至少 \(\gg_\ell x/(\log x)^2\) 个 \((B,m)\)。

## 4. 计数与平方自由性

每个筛余的 \(m\) 满足 \(1<m<x\)，因为 \(m=(q+1)/(2B)>x^{49/50}/4\)。
它的素因子均至少为 \(z\)，而 \(z^5=x\)，故 \(1\le\Omega(m)\le4\)。
又因 \(x^{2c}<z\)，\(n=Bm\) 中小于 \(z\) 的素因子恰好是 \(B\) 的全部素因子，
每个都只出现一次。由 \(q\) 可恢复 \(n,B,m\)，所以各对给出不同的素数 \(q\)。

若 \(n\) 非平方自由，必有 \(p\ge z\) 使 \(p^2\mid n\)。这类 \(n\) 至多有
\[
              \sum_{j\ge z}\left\lfloor\frac{x}{j^2}\right\rfloor
                  \ll x^{4/5}=o\!\left(\frac{x}{(\log x)^2}\right)
\]
个。去掉它们仍有命题所需的下界。此时 \(\omega(n)=r+\Omega(m)\)，证毕。

## 文献与核验范围

* **[BV]** Enrico Bombieri，[Le grand crible dans la théorie analytique des nombres](https://www.numdam.org/item/AST_1987__18__1_0.pdf#page=58)，
  Astérisque 18（1974，1987 增订版），第 7 节定理 17，印刷第 57 页、PDF 第 58 页。
  Bombieri–Vinogradov 定理允许任意固定 \(A>0\)，模数上限可取
  \(\sqrt x/(\log x)^{24A+46}\)。原文注明隐常数不能有效计算，故这里未给出 \(x\) 的显式起点。
  首页标注 © Société mathématique de France 1974，保留全部权利。本页仅链接和引用结论。
* **[MZ]** Kaisa Matomäki、Sebastian Zuniga–Alterman，
  [Weighted sieves with switching](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/986429394BA969687D48224E177E2F1C/S0305004125000258a.pdf/weighted_sieves_with_switching.pdf#page=5)，
  Math. Proc. Cambridge Philos. Soc. 179 (2025), 351–372，DOI `10.1017/S0305004125000258`。
  第 355 页定义 2.4、式 (2.3)、(2.5) 及第 356 页引理 2.5。
  引理的常数只依赖 \(\theta\) 与定义中的隐常数。原文许可为 CC BY 4.0。

两份原文于 2026-12-17（北京时间）核对。上述命题是标准筛法在该参数范围的推论，
没有主张首创性。素数定理、Mertens 公式、平均分布定理与线性筛的应用均为手证，未在 Lean 中形式化。
