# 文献与优先权记录

检索日期为 2026-12-15 至 2026-12-17（北京时间）。符号矩阵均指实矩阵。正文参考位置以相应版本为准。这里的文献副本用于本地核对，原作的署名和授权各自独立。

## 模 8 候选的距离与覆盖

2026-12-17。这里的四行周期互补是下列 [PCS] 的既有对象。压缩、频谱条件、Goethals–Seidel 拼装和 Turyn 正例按已有工作使用。下列两篇只提供证明工具：

* **[Ka] Thomas Karam**，[High-rank subtensors of high-rank tensors](https://arxiv.org/pdf/2207.08030v3#page=13)，v3，CC BY 4.0。第 13 页命题 4.1 给出矩阵不交秩至少为改变对角元后最小秩的三分之一。[长度 863 的引理](../notes/joint-863.md)代入具体循环矩阵得到 144；[四次和估计](../notes/slice-spacing.md)还对全部非特殊标签及固定对角扰动求和，不能由这个逐矩阵估计直接代替。
* **[GW] W. T. Gowers、J. Wolf**，[Linear forms and higher-degree uniformity for functions on \(\mathbb F_p^n\)](https://arxiv.org/pdf/1002.2208v1#page=12)，v1，arXiv 非独占分发许可。第 12 页引理 3.1 用一次差分得到秩为 \(r\) 的二次相位均值模至多 \(p^{-r/2}\)。本地二元版本在[行和计数](../notes/odd-shells.md)第 2 节直接推导。

随机次序取独立集用的是经典 Caro–Wei 界，[不交球证明](../notes/packing.md)第 1 节重证所需形式。有限域特征正交、布尔多项式插值、信息集计数、熵界及二阶矩法本身均不主张首创。无穷多已知正例的参数使用 [Turyn 公式](../notes/twin-rigidity.md)、[筛法与原文页码](../notes/rough-parameters.md)和[短轨道剔除](../notes/spacing.md)；长度 715、867 的[方阵复核](../checks/check_proper_compressions.json)验证的是正例，不是随机输入的极限定理。

本地待外审的具体命题是：[按见证分配的稀疏覆盖界](../notes/sparse-cover.md)、[固定每条行和时的邻居阈值](../notes/slice-spacing.md)、[混合层有限界](../notes/gap-863.md)和[不交球计数](../notes/packing.md)。对象是四条有序符号行，距离按输入坐标计，既不是 Hadamard 矩阵等价类的数量，也不是整个方阵的变更距离。检索不足以排除互补序列、差族、编码论或二次曲面关联估计中的同等结果。未确认首创性，未获外部同行评议。关于 3452 阶，只引用下文 [EKLO] 第三版所列状态，不能由局部排除推断一般不存在。

## 四循环分类与计数的先例

2026-12-17 核对以下原文。将局部工具、四块输入的已知存在例和本地手证分开记录。

* **[PCS] Dragomir Ž. Đoković**，[Periodic complementary sets of binary sequences](https://arxiv.org/abs/0708.0053)，§1、§2。周期自相关之和为冲激的符号序列组是已有的 PCS 对象。本地[任意前三行](../notes/prefix-bound.md)问的是有序输入能否补第四行的比例，不是提出新的四行对象。
* **[DK] Đoković、Kotsireas**，[Compression of Periodic Complementary Sequences and Applications](https://arxiv.org/pdf/1302.0571#page=8)，Des. Codes Cryptogr. 74 (2015), 365–377，DOI `10.1007/s10623-013-9862-z`。§5 定义 3、定理 3 式 (18)–(19) 给出按同余类求和及互补性的保持；功率谱非负筛选也是已有方法。[素幂](../notes/shell-energy.md)、[长链](../notes/long-chains.md)和[四对根](../notes/four-roots.md)把压缩用在同一平方目标的多个独立分量上。压缩后能量合格不等于能解压成互补组。
* **[BEG] Tamir Bendory、Dan Edidin、Ivan Gonzalez**，[Finite alphabet phase retrieval](https://arxiv.org/pdf/2301.10647v2)，v2，定理 3.1、4.3。讨论有限字母信号的等自相关与等差多重集划分，后一定理允许零，其余字母有一般性假设。本地固定字母 \(0,\pm1\)，非零字母互为相反数，另要求偶对称且只在原点为零。不能把一般位置结论直接当成本地固定字母的根数分类。
* **[MS] Kamalakshya Mahatab、Kannappan Sampath**，[Chinese Remainder Theorem for Cyclotomic Polynomials in Z[X]](https://arxiv.org/pdf/1401.7696v3)，J. Algebra 435 (2015), 223–262，DOI `10.1016/j.jalgebra.2015.04.006`。定理 2.4、2.6 讨论互素因子的 Smith 形分解与素幂初等因子。整数圆分映射不是任意局部值都能拼接的域上 CRT。[短链算法](../notes/short-chains.md)只对指定局部平方根的相对定号作判定；[长链证明](../notes/long-chains.md)另用共同标签和同余类均值处理四项以上的链。

后三篇所查 arXiv 版本均标注非独占分发许可；本次只作原文核对和链接。频谱约束、条件耦合、熵不等式、矩方法、有限域范数及有理多项式分解均按既有工具处理。本地[尾行方向界](../notes/tail-polynomial.md)和[前缀界](../notes/prefix-bound.md)给的是两个不同样本空间上的显式常数。本次检索不能排除相位恢复、同差集、低峰值序列或概率浓缩文献中存在更强或等价的结论，未认定首创性。

## 固定前行的四循环补全

**问题边界。** 局部记号为长度 \(n\)、参数 \(q=2n-1\)、方阵阶 \(4n=2(q+1)\)。
式 \(F^2+A^2=q\delta_0\) 与已有的对称循环 Turyn 对完全相同，不是新构造对象。
本地[定理 A、D](../notes/twin-rigidity.md)固定具体 \(A\)，求所有 \(F\) 并只对 \(F\mapsto-F\) 取商；
存在性、排除某些 \(q\)、把整组按下标自同构分类和这里的固定输入唯一性是不同断言。

* **[T] R. J. Turyn**，[An infinite class of Williamson matrices](https://doi.org/10.1016/0097-3165(72)90095-7)，JCTA 12 (1972), 319–321。素幂 \(q\equiv1\bmod4\) 的正例属于经典构造。书目和定理范围另见下列 [YY]、[KT2]；[本地第 5 节](../notes/twin-rigidity.md)用射影直线直接核验所用的坐标公式。
* **[YY] Koichi Yamamoto, Mieko Yamada**，[Williamson Hadamard matrices and Gauss sums](https://www.jstage.jst.go.jp/article/jmath1948/37/4/37_4_703/_pdf#page=12)，J. Math. Soc. Japan 37 (1985), 703–717，§4 第 714–716 页，两平方 Williamson 方程的等价表述及行和必要条件。故 \(1725\) 的两平方排除只是一项代入。
* **[LS] Lang, Schneider**，[Turyn type Williamson matrices up to order 99](https://link.springer.com/article/10.1007/s10623-011-9492-2)，Des. Codes Cryptogr. 62 (2012), 79–84。原刊摘要为至 99 的计算分类，存在时按其等价关系恰一类。[长度 15 的两种补全](../notes/twin-semiprime.md)由乘子 11 互换，且该乘子保持前行；因此不与这个分类矛盾。
* **[KT1] Jeffery Kline**，[Turyn converse，v0.2.0](https://github.com/jeff-kline/turyn-converse/tree/v0.2.0)，2026-08-03，作者公开稿。定义中 \((R,S)=(F,A)\)。在 “Frobenius multiplier, exact signs” 中假设 **\(q\)** 为素幂，得到特定的带符号乘子；这不等于[素幂下降](../notes/twin-prime.md)对 **\(n\)** 为素幂的假设。小规模样本中乘子群恰由特征素数生成的观察不是一般分类证明。
* **[KT2] Jeffery Kline**，[Progress on Turyn's converse: general symmetry theorems and coverage below 10,000](https://github.com/jeff-kline/turyn-converse-progress/blob/main/paper/main.tex)，2026-10-21，v0.1.0，DOI `10.5281/zenodo.23545780`。其 \((A,B)=(F,A)\)。§1 已有系数倍乘恒等式；§2 D1、T4、T5 分别涉及共同乘子、指数二和奇指数的素数纤维。T5 已给出 \(p\le k^2+k+1\)，[本地第 6 节](../notes/twin-rigidity.md)仅使用唯一性把双行条件改成只验前行。还须区分该稿的模 16 公式与本文模 16 四行相关和（相当于两平方方程模 8）。有限覆盖证书未在此重跑。
* **[KMTZ] Hadi Kharaghani, Ali Mohammadian, Behruz Tayfeh-Rezaie, Vlad Zaitsev**，[A Search for Hadamard Matrices of Near-Williamson Type](https://arxiv.org/pdf/2605.08661v2)，以 v2 正文署名为准，页脚 2026-09-06，标题页 9 月 9 日。§4.3 式 (10)–(12) 已有先定同异号、再解二元线性系统、回代精确等式的步骤；不把这两轮消元当成首创。[反射补全](../notes/reflection-pair.md)对任意两前行另给出域分量计数、倍乘传递和压缩障碍。
* **[NW] Vlad Zaitsev**，作者站点的 [NW59.txt](https://www.cs.uleth.ca/~zaitsevv/nw/NW59.txt)、[NW73.txt](https://www.cs.uleth.ca/~zaitsevv/nw/NW73.txt)。2026-12-16 比对四行及换行，分别为 240、296 字节，SHA-256 均与[本地记录](../checks/reflection_pair.json)相符。用于已知非重复前行的独立复核，不作为本项目新构造。

**乘子与优先权。** [本地定理 E](../notes/twin-multipliers.md)限于经典有限域公式生成的输入，允许交换两条后行。Frobenius 给出的子群、一般圆分下降、已有系数倍乘法都不是这里的优先权主张。本文用二项式支集和带奇偶的整数差来排除额外乘子，对高次素幂还计算前行单独的稳定子。关联的 Paley 会议矩阵、自同构群、相对差集和负循环模型中是否已有等价结论仍须逐项对照。没有凭本次检索认定上述定理、算法或常数首创。

**理论工具。** A. K. Lenstra、H. W. Lenstra Jr.、L. Lovász，[Factoring polynomials with rational coefficients](https://link.springer.com/article/10.1007/BF01457454)，Math. Ann. 261 (1982), 515–534。只使用有理系数多项式的多项式时间分解，[本地第 4 节](../notes/twin-rigidity.md)给出变次数圆分域中二次提根的归约。复算用的分裂素数局部枚举没有这一复杂度保证。
[密度证明](../notes/twin-density.md)采用 Bombieri [§7 Théorème 17](https://www.numdam.org/item/AST_1987__18__1_0.pdf#page=58) 和 Montgomery–Vaughan [Theorem 2，(1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)。本地的下密度是以 \(q\equiv1\bmod4\) 的素数为分母的下界，不称其为移位素数大素因子问题的最佳结果。

## 直接影响本项目的结果

* **[CKLY] Meng-Yue Cao, Jack H. Koolen, Yen-Chi Roger Lin, Wei-Hsuan Yu**，[The Lemmens-Seidel conjecture and forbidden subgraphs](https://arxiv.org/abs/2003.07511)，JCTA 185 (2022), 105538，DOI `10.1016/j.jcta.2021.105538`。[Djaljapayan、Liao、Yu 的定理 1.3](https://arxiv.org/pdf/2611.34855v2)列出该界。在维数 \(d\ge185\) 时，夹角余弦绝对值为 \(1/5\) 的等角线至多 \(\lfloor3(d-1)/2\rfloor\) 条。[循环四层证明](../notes/cycle-shell.md)第 3 节把公共邻点分色后应用此界。2026-12-16 核对在线原文，不另分发论文。
* **[W] Curtis Bright**，[A New Form of Williamson’s Product Theorem](https://arxiv.org/pdf/1711.07056v1)，2017-11-19。第 1 页定理 1 明列 Williamson 1944 年的奇数阶乘积条件，定理 2 讨论偶数阶。[四色笔记](../notes/colour-lift.md)的起点归于前者。原始论文见 Williamson, Duke Math. J. 11 (1944), 65–81，此次通过 Bright 核对。路径定号及进位判据的优先权待查。
* **[KD] Jeffery Kline**，[Which deficits occur for maximal partial Hadamard matrices?](https://github.com/jeff-kline/maximal-hadamard-deficits/blob/v1.0.0/paper/main.tex)，2026-12-15，v1.0.0，DOI `10.5281/zenodo.25249135`。合并所有正四倍数时，极大部分方阵的正缺额恰为 8、12 和所有至少 14 的整数。缺 9、10、11、13 行时分别至少能增加 1、2、3、1 行。[最后十二行](../notes/last-rows.md)里的相应存在性结论有此先例。固定长度下全部可加方向的相容性另需论证。
* **[KS] Jeffery Kline**，[Prescribing the size of maximal partial Hadamard matrices](https://github.com/jeff-kline/prescribed-maximal-hadamard-sizes/blob/main/paper/main.tex)，2026-12-15，v1.0.0，DOI `10.5281/zenodo.25249694`。定理 1 对充分大正四倍数 \(n\) 实现区间 \([n^{2/3}(\log n)^\epsilon,cn]\) 中每个整数作为极大部分矩阵的缺额。使用四列反射与筛掉不再是符号的行。摘要还给出 Young 构造的两个低权块在指定对称代数内的下界。两份 Kline 稿件均按公开预印本处理，未核定再分发授权。

* **[V] Eric P. Verheiden**，1978 年 Caltech [博士论文与摘要](https://thesis.caltech.edu/2899/)，DOI `10.7907/N7SA-NA13`，明确说明缺至多七行时可补成符号方阵。其 1980 年论文 [Integral and rational completions of Hadamard matrices](https://www.sciencedirect.com/science/article/pii/009731658090028X)，JCTA 29，336–345，第 3.9 定理讨论至十二行的**整数**补齐。文末还提及 Hall 的 12 阶缺八行反例，并在式 (3.30) 给出 24 阶缺十二行的不可加行例子。不能把整数补齐当作符号补齐。已核对摘要和期刊网页正文；[本地判据](../notes/last-rows.md)限制在四倍奇数，未完成优先权核查。
* **[MT] Akihiro Munemasa, Hiroki Tamura**, [The codes and the lattices of Hadamard matrices](https://arxiv.org/pdf/1006.2414v3)，2011-10-22，式 (2)、引理 3 和 6(i) 是[码格判据](../notes/code-lattice.md)的必要性与整数提升依据。
* **[E] Noam D. Elkies**, [A characterization of the \(\mathbb Z^n\) lattice](https://arxiv.org/pdf/math/9906019) 式 (3)、(8)、(15)、(17)；[Lattices and codes with long shadows](https://arxiv.org/pdf/math/9906086) 定理 1 与第 3 页的分类。用到 theta 变换、无单位向量的单模格在特征缺口 8 时允许的秩。
* **[G] Mark Gaulter**, [Characteristic vectors of unimodular lattices which represent two](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.594.pdf)，JTNB 19 (2007)，405–414，定理 1.1 给特征缺口 16 时的秩界 89，式 (3.2) 为三次层计数的二次多项式版本。缺口 24 的有界性已见同作者 [1998 年论文](https://doi.org/10.4310/MRL.1998.v5.n3.a8)，该篇 DOI 已核对，未获得可逐页比对的全文。这里的 [608 估计](../notes/cubic-shell.md)使用根轨道的有限分类；未判定已有文献的最佳数值。
* **[SC] Sihan Chen**, [Long shadows, extremal shells of integral lattices, and stable intersection forms of smooth fillings](https://hexagonmath.org/pdf/2612.00122v1)，2026-12 预印本。第 2 节高斯二阶矩与紧性证明处理最短特征向量；第 5 节研究固定层计数。项目中的奇长度版本另需处理尚无影单位向量的情况。以上文献在 2026-12-16 按在线原文或注明的摘要核对，不推定再分发权。

* **[C12] Claude, [Hadamard matrices of orders 668, 716, 892, 1132, 1244, 1388, 1436, 1676, 1772, 1916, 1948 and 1964](https://hexagonmath.org/pdf/2611.00637v1)**，Hexagon 2611.00637v1，2026-11，预印本。§3.2 定理 5 给出陪集边框，§3.3 第 9 页命题 8 与附录 C 用计算处理了指数 4、6、8 的四函数核。[本地补边框手证](../notes/border12.md)只假设行 Gram，仍需要先构造这样的符号阵。原文按在线阅读使用，未核定再分发授权。最小未决阶数以 [EKLO] 第三版的引言和表 5 为本次筛查基准。

* **[KR] Jeffery Kline, [Regular Hadamard matrices from products of two prime powers](https://hexagonmath.org/pdf/2612.01808v2)**，Hexagon 2612.01808v2，稿内版本 1.0.1，2026-12-13，DOI `10.5281/zenodo.25166454`。§3 命题 4 的必要性针对指定乘法公式；§4 引理 5 给出直线的交替分组和频率化简。§11 第 10–11 页提出得到 \(213=3\cdot71\) 的两条途径，另问乘法后如何保持式 (1)。[本地证书](../notes/regular213.md)只解决该参数的正则存在性，不回答 71 的两种输入是否存在，也不证明可迭代性。不能以原文的问题代替独立优先权核查。
* **[EKLO] Ronan Egan, Ilias S. Kotsireas, Stephen London, Pádraig Ó Catháin, [Recent progress in the construction of Hadamard matrices](https://arxiv.org/pdf/2610.27175v3)**，v3，2026-12-13，CC BY 4.0。2026-12-17 复核第 2 页引言及第 10 页表 5：该版列出的 61 个不超过 10000 的未决阶中，最小是 \(3452=4\cdot863\)。这是该版文献的记录，不能据此断定之后没有新结果。定理 3、5、6 分别给出无边框、四列边框及子群陪集边框的拼装条件；表 1 记录十二个具体阶数。定理 5 要求偶长四序列的非零位移总自相关恒为 \(-4\)，并没有给出所有偶长的输入。
* **[DZ] Dragomir Ž. Đoković, Kaiming Zhao, [An octonion algebra originating in combinatorics](https://arxiv.org/pdf/1002.2752v2)**，v2，2010-06-16。第 2 页 Yang 公式中的星号为 Laurent 反演。范数乘法不自动保持系数为符号或支集互不相交。
* **[KR933] Jeffery Kline, [A regular Hadamard matrix of order \(4\cdot933^2\)](https://github.com/jeff-kline/regular-hadamard-933/tree/v0.1.0)**，v0.1.0，2026-11-19，版本 DOI `10.5281/zenodo.24377124`。[原文](https://github.com/jeff-kline/regular-hadamard-933/blob/v0.1.0/paper/main.tex)第 6 节的推论给出：对该文固定四词所允许的素数，至 \(X\) 的数量为 \(O(1+\log X)\)。这是特定词组的算术稀疏性；[period.md](../notes/period.md)的 \(O(\sqrt X)\) 界处理固定八类内允许变化的全部整系数数据。两者参数族不同。

* **[JK] Jeffery Kline, [Partial Hadamard matrices with deficit near \(n^{2/3}\)](https://github.com/jeff-kline/partial-hadamard-two-thirds/blob/e7fc2565baf79fc827ea74ef0087ca597c012736/paper/main.tex)**，[原文 TeX](https://github.com/jeff-kline/partial-hadamard-two-thirds/blob/e7fc2565baf79fc827ea74ef0087ca597c012736/paper/main.tex)，文件标题页日期 2026-12-14，v1.0.0，GitHub 上 2026-12-15 可读。核对 Git blob `79dcdc51fa7db003e54a8062ade564a420266adc`。GitHub API 标注仓库 GPL-3.0，不单独推定论文再分发许可。定理 1 和 “How small can the extra factor be?” 已给出本项目最初计算出的 \(2/3\) 指数和同级双指数慢因子，同时说明 Young 两块构造的下限。极大性论证也是已有的。**定理 3** 给出 \(n\equiv4\bmod8\) 时删除至多 \(P^{1/4}/4\) 行不能净增一行；§6 的好列、奇分母与线性无关论证是 [repair.md](../notes/repair.md) 的起点。其形式化范围见文末说明。仓库公开稿不等于期刊审稿通过。
* **[Y] Caden Young, [An Asymptotic Form of the Hadamard Conjecture](https://arxiv.org/abs/2612.12372)**，v1，2026-12-08，[原文](https://arxiv.org/pdf/2612.12372v1)，CC BY 4.0。定理 1：指定正四倍数列数的缺行上界 \(O(n^{3/4})\)。
* **[Y+] 同题[扩展版](https://hexagonmath.org/2612.00752v1)**，2026-12-08，[原文](https://hexagonmath.org/pdf/2612.00752v1)，CC BY 4.0。此处采用其编号：§2 两方向补列，§3–4 Paley 块与取整，引理 3 及 §5–6 的符号矩阵构造，特别是式 (13) 和 §6.3。不能将扩展版引理编号直接套到 arXiv 版。
* **[K] Alexander Kolpakov, [Hadamard orders in short intervals](https://hexagonmath.org/2612.00445v3)**，v3，2026-12-05，[原文](https://hexagonmath.org/pdf/2612.00445v3)，CC BY-SA 4.0。§4 式 (2) 控制精确长度的包宽；引理 5、§5 及推论 7 已使用取一行和按整块拆分的办法。其解析输入为 Drappeau–Shao 的光滑数求和结果。本地 v2 留作版本对照。
* **[H] Michael Harm, [Refinements for primes in short arithmetic progressions](https://arxiv.org/abs/2507.15334)**，v2，2026-05-19，[原文](https://arxiv.org/pdf/2507.15334v2)，arXiv 非独占分发许可。条件 1.2 和推论 2.12 中的连续均方积分；这是 [deficit.md](../notes/deficit.md) 与 JK 的差别之一，结果的量级相同。JK 使用 Koukoulopoulos 的估计。
* **[TZ] Jesse Thorner, Asif Zaman, [Refinements to the prime number theorem for arithmetic progressions](https://arxiv.org/abs/2108.10878)**，v2，2021-09-21，[原文](https://arxiv.org/pdf/2108.10878v2)，CC BY 4.0。定理 2.1 式 (2.1) 的全特征零密度估计。

## 筛查与尚未解决的优先权问题

**最小未决阶数的版本边界。** [Bounds Ledger 快照](https://u00dxk2.github.io/bounds-ledger/c/23a.html)中 2676 这一条的变更日为 2026-12-05，并非快照日 2026-12-13。此后 Miller 于 2026-12-07 向 [EKLO] 作者通报了 2676 阶构造（该文 [R24]）。[第三版第 10 页](https://arxiv.org/pdf/2610.27175v3#page=10)已记载此构造，表 5 从 3452 开始。这里按综述转述，没有独立核验 Miller 的矩阵；旧条目不能用来推翻该版排序。

2026-12-16 对 OpenAI 与 Anthropic GitHub 数学材料的筛查，以及 OpenAI 循环 Hadamard 稿件的可迁移性边界，见[专项记录](openai-anthropic-math-tools-2026-12.md)。该稿的一阶局部线性化与本项目进位法相似，但其圆分下降依赖的素数阶数匹配在 \(431\nmid432\) 处失效。

检索了 [arXiv](https://arxiv.org/search/?query=partial+Hadamard&searchtype=all&order=-announced_date_first)、[Hexagon](https://hexagonmath.org/search?q=hadamard)（[检索页](https://hexagonmath.org/search?q=hadamard)，共 63 条，保存的是首屏 50 条）、[GitHub](https://github.com/search?q=%22partial+Hadamard%22&type=repositories) 和 OpenAlex；其中 GitHub 的按新建时间检索找到了 JK。还查看了 [Kline 关于阶数的条件结果](https://hexagonmath.org/pdf/2612.00583v1)、[Banica 的计数问题](https://hexagonmath.org/pdf/2612.00499v1)和 [Paley 子矩阵](https://hexagonmath.org/pdf/2612.01003v1)。这些不能替代固定列数下的换行审查。

二次剩余码平方根界与倒数变换有经典背景。[repair.md](../notes/repair.md) 直接证明所用的有限域支撑界，不依赖任何未写出的编码论定理。待查的是奇分母整性在换行问题上的应用，以及全补齐时以缺行数计的距离下界。现有检索不足以排除数学论坛、个人主页、尚未收录的预印本和同日更新的仓库中有同等或更强结果。
