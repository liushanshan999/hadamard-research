# Hadamard 猜想：指定列数的正交符号行

2026-12-17 · 研究中。若 \(n>0\) 且 \(4\mid n\)，能否在 \(\{-1,1\}^n\) 中取到 \(n\) 条两两正交的行？**这里没有证明完整猜想。** 以 \(R(n)\) 记最大行数。给定某个部分矩阵后，改动它的难度与 \(n-R(n)\) 是不同的问题。

## 四循环的局部障碍

下文以 \(n\) 表示一条循环行的长度，方阵阶数为 \(4n\)。四条符号行的总周期自相关恰为 \(4n\delta_0\) 时能拼出方阵。把整数等式放宽到模 8，再要求四个行和的平方和等于 \(4n\)，还差多远？距离按四条输入行中改动的位置数计算。

* **所有充分大的奇数长度。** 固定任一允许的有序行和层，均匀取通过模 8 的输入。半径 \(0.0177(4n)\) 内有整数解的比例至多 \(e^{-0.000055n+o(n)}\)，目标可以改变行和。还能取至少 \(2^{3.116n}\) 个互不相交、均无整数解的此类球。[前缀概率](notes/prefix-bound.md) · [行和计数](notes/odd-shells.md) · [稀疏覆盖](notes/sparse-cover.md) · [不交球证明](notes/packing.md)
* **最短反射倍乘轨道 \(h_*/\log n\to\infty\)。** 这些球还能同时做到：每个球在每个允许行和层都有至少 \(2^{0.013n}\) 个其他模 8 候选。典型最近邻的相对距离为 \(H_2^{-1}(1/8)=0.01712865\ldots\)。此类长度包括无穷多已有经典整数解的合数。[距离阈值](notes/spacing.md) · [逐层邻居](notes/slice-spacing.md) · [参数来源](notes/rough-parameters.md)
* **长度 863，单独有限估计。** 按通过两项筛选的实际四元组等权，超过 99% 在 61 位内能到达另一模 8 组，却到不了整数解。超过三分之一在此半径内至少有 100 个其他模 8 组，其中有通过行和平方和筛选的不同层邻居，没有同层邻居或整数解。这样的球可取至少 \(2^{2683}\) 个两两不交。逐行固定行和时，超过 \(499/500\) 的起点自身不是整数解，且同层最近邻距离为 62 或 64。[联合分母](notes/joint-863.md) · [61 位估计](notes/gap-863.md) · [固定同层](notes/slice-863.md) · [有限不交球](notes/packing.md)

这里的整数障碍只针对给定半径，不能排除从其他输入直接构造方阵。长度 [715、867 的已知 Turyn 正例](notes/proper-compressions.md)分别拼出 2860、3468 阶方阵，全部不同行对已[独立核对](checks/check_proper_compressions.json)。[完整真商纤维](notes/proper-walsh.md)和[任意重选其余行](notes/shell-distance.md)使用不同条件与距离。

**本节复算。** 在本工作区根目录用 Python 3.11 或更高版本按顺序执行，保留断言。脚本以标准库写出同名 JSON。复算主线与正例不需要运行后文其他分支。

```powershell
foreach ($name in @(
  'prefix_bound','check_prefix_bound','joint_863','odd_shells',
  'check_spacing','spacing','slice_spacing','cross_slice','slice_863','check_slice_863',
  'check_sparse_cover','energy_slice','gap_863','check_gap_863','packing','check_packing',
  'proper_compressions','check_proper_compressions'
)) {
  python -B -X utf8 "hadamard/checks/$name.py"
  if ($LASTEXITCODE -ne 0) { throw $name }
}
python -B -X utf8 hadamard/checks/verify.py --extend
```

[不交球证书](checks/packing.json)和[独立复算](checks/check_packing.json)使用两种行和权重计数；[61 位证书](checks/gap_863.json)和[独立复算](checks/check_gap_863.json)给出严格分数。[SparseCover.lean](lean/SparseCover.lean) 从局部概率界和反向计边前提推出三次覆盖不等式。有限域分解、渐近误差、有限阶数值和不交球推论仍非端到端形式化。[文献与优先权边界](literature/README.md)

## 其他构造路线

**3452 阶。** [研究入口](notes/order3452.md)。[矩判据](notes/moment-lift.md)把四个长度 863 的非全恒定符号块的精确互补性化为 397 个模 863 的等式。若各非零位移的总自相关除以 4 后均为 2、4 或 8 的倍数，则分别只需 356、312 或 268 个等式。[四色路径](notes/colour-lift.md)可从 431 个颜色直接恢复满足第二档的反射对称符号列。四块后行若限制为 \(\delta_0\pm F\)，重复前行由 \(1725\equiv6\pmod9\) 严格排除；不同前行给定后至多有一对尾行，行和筛选留下十组必要三元组但未穷尽输入。[精确含义](notes/prime-fibers.md)。这些结果不排除一般四块构造或 3452 阶方阵。

**素数幂根纤维。** [完整证明](notes/prime-fibers.md)给出从任意平方目标出发的多项式位复杂度根列举，并用精确壳图刻画每个可实现目标的全部根。最大无序根数为 \(2^{a-1}\)（\(p\equiv1\bmod4\)）或 \(2^{\lceil a/2\rceil-1}\)（\(p\equiv3\bmod4\)），两界都有显式无穷参数族达到。辅助平方目标的高纤维不自动给出四块正例；3452 阶边界见上。

**码格判据。** [奇长度等价](notes/code-lattice.md)适用于所有奇数 \(m\ge3\)。对四块同步移位不变的长度 3452 模 863 自对偶码，最小奇平方长度达到 **708523** 即可得到完整方阵。证明从[三层缺行界](notes/cubic-shell.md)、[四层放宽](notes/quartic-shell.md)推进到[循环差分](notes/cycle-shell.md)、[距离多项式](notes/shadow-distance.md)和[正核判据](notes/shadow-positive.md)。门槛再降至 706797 时，[距离 5](notes/shadow-five.md)给出反设的必要条件。[满周期行](notes/cyclic-rows.md)第 4 节把四块构造写成两个多项式，已核对[全部 864 对常数参数](checks/cyclic_chart.json)。[最后十二行](notes/last-rows.md)研究给定 3440 行时如何找全可加行。未找到所需初始码或部分矩阵。

**进一步筛选。** [定号矩阵](checks/colour_rank.json)在长度 863 的理论秩下界为 215。[Klein 分支](notes/klein860.md)固定 11 对投影时，模 32 的 14437 个候选都未通过模 64，换零层后该障碍消失。[32 元商](notes/walsh32.md)在指定投影下排除了 2246 张第二表对应的全部 416 点扩展。[模 31 的列关系](checks/frame124.json)在 124 行的正交符号阵上至少用 13 列，两条独立关系的支集并至少用 15 列。

**边框路线。** [只假定行内积的补框公式](notes/border12.md)已在五个小阶实例检查。[两个与更多陪集](notes/quotients3452.md)、[六个陪集](notes/six143.md)、[32 元商的压缩表与边框](notes/walsh32.md)、[循环 Legendre 对](notes/multipliers1725.md)分别排除部分对称性。压缩表成立不代表完整符号核心或边框存在。

**1728 阶精确核心。** 四条 432 项符号串在 431 个非零位移上的总自相关都为 4，核心的行、列 Gram 已逐对复验。固定一侧后的可加行来自 862 维模 431 自对偶码。平移子群至多有四个元素。单边四类直积已排除四个原始符号串的全部独立 \(V\) 平移。对固定核心，还可同时排除时间错位 \((0,m,m,0)\) 与二元偏移和为零的组合，覆盖 27 个时间错位和 256 组相对二元偏移。宽 1724 的一般边框仍待构造。[核心核验](checks/core432.json) · [补全判据与平移证明](notes/core432.md) · [进位证明及复算](notes/direct27carry.md) · [431 循环限制](notes/direct27border.md)

**五元平面的 Legendre 对。** 固定合格的 75 元商及中心后，超过 99.999976% 的 \(2^{396}\) 个对称差产生满秩的重合数奇偶方程，每个有 \(2^{165}\) 个解。精确重量及整数重合数仍未满足。[计数推导](notes/plane25.md) · [复算程序](checks/plane25_count.py)

[Klein 四元群](notes/klein860.md)的 860 点核心在十二阶作用下还留两类[实际压缩表](checks/cycle860.json)。六个小参数核心的[完整证书](checks/edge16.json)共[复核 544 个位移](checks/check16.json)，两种九点等号核心还缺[60 阶边框](notes/frame16.md)。

**完整方阵实例。** [参数 213 的正则构造](notes/regular213.md)给出 \(181476=4\cdot213^2\) 阶矩阵，行和与列和均为 426。只用[四行符号证书](checks/regular213.txt)及[独立复核器](checks/check213.py)即可检查全部 45,369 个群平移；[生成器](checks/regular213.py)还能按需计算任意一行或一列。[核验结果](checks/regular213.json)和 [Lean 拼装定理](lean/Regular.lean)分别覆盖具体输入与一般推论。此处考察的是正则性，不据此主张该阶数首次有 Hadamard 方阵。

**第二个正则实例。** [参数 355 的构造](notes/regular355.md)给出 \(504100=4\cdot355^2\) 阶矩阵，行和、列和均为 710。[四行证书](checks/regular355.txt)及其[标准库复核](checks/check213.py)覆盖全部 126,025 个群平移。[生成器](checks/regular355.py)与[核验记录](checks/regular355.json)另给出两组互补表和逐点检查。两阶都只是特例。

| 问题 | 当前证据 | 还缺什么 |
|---|---|---|
| 构造尽可能多的行 | [缺行上界](notes/deficit.md)与 Kline 的公开稿同量级，作为复现；[四等份方核](notes/quarters.md)、[整数账本](notes/ledger.md)、[字表审读](notes/packet-review.md) | [一般二阶块障碍](notes/general-tail.md)排除这套整张符号规则，非平方参数需另寻构造 |
| 能否增一行 | [带间同步与降次](notes/beyond-root.md)：充分大时 \(k\le P^{3/5}/8\) 不可净增；[内部审读与降次推导](notes/band-review.md)、[特殊方向计数](notes/special-review.md) | 手证。有限域整性、Weil 界、斜率分类与构造衔接尚未全部形式化 |
| 能否补成方阵 | [两方向及撤行代价](notes/obstruction.md) | 删除完整半块后的计数仍为手证 |
| 修改小块 | [单余项模 32、双余项模 64 障碍](notes/residual.md)、[斜 Paley](notes/alternate-algebra.md)、[三块放大](notes/amplifier.md)、[首项限制与共享字表](notes/split.md) | 共享移位部分可独立实现；仍需配合中点误差设计外部相关项 |

比较对象是 [Kline 公开稿](https://github.com/jeff-kline/partial-hadamard-two-thirds/blob/e7fc2565baf79fc827ea74ef0087ca597c012736/paper/main.tex) 规定的矩阵，特别是其定理 3 的 \(n\equiv4\pmod8\) 分支。极大性和原始换行界属于已有工作。这里的改进是待核验的研究推导，无外部同行评议或优先权认定。详见[来源与版本](literature/README.md)、[选题记录](candidates.json)。

**换行界的演进。** Kline 的 \(P^{1/4}/4\) → [平方根端点](notes/repair.md)（[初审](notes/repair-review.md)、[端点复核](notes/repair-review-v2.md)）→ [四值插值和模 4 降次](notes/beyond-root.md)。最后一版在 \(P\ge n^{1/3}(\log n)^{-\epsilon}\) 时排除删除至多 \(n^{1/5}(\log n)^{-3\epsilon/5}/8\) 行后净增一行。即使同阶另有方阵，这个结论也可以成立。

**当前的正交性问题。** [四等份方核](notes/quarters.md)内部满足 \(TM^T=MT^T\)，但[六组目标尺寸](checks/ledger.json)均不能通过原逐表规则拼装。[共享位置实验](checks/overlay.json)只填了外部斜移位。[奇偶障碍](notes/parity.md)还排除了相同消项条件下的全奇整数系数。

放宽逐对消项后，[新填法](notes/frequency.md)能让三个账本例子的零延迟与 \(S=i\) 同时达标。另一个 28,800 阶诊断例连全部恒等层交叉项也消去了，但第 2 组对比方向仍有 78 个非零延迟失败。[整数复算](checks/frequency.json)使用多项式系数，没有建立巨型稠密阵。

**为何重排仍不够？** 若第 2 组外部系数共用二阶 Walsh 末位，任意实前缀都要服从[分块平方和不等式](notes/tail.md)，与非零等幅系数矛盾。逐块混用 \(W,R\) 时，[精确筛选](checks/mixed_tail.json)在 \(K=8,16,32\) 仍无解。[一般二阶块证明](notes/general-tail.md)进一步允许任意二阶符号块和整体消项，在文中移位及重叠条件下迫使所有外部系数为零。[整数检查](checks/general_tail.json)独立核对了小阶数。结论不排除稀疏系数、不同核心或一般 Hadamard 矩阵。

**固定周期分组的边界。** [周期计数](notes/period.md)允许八类里的符号表和偶部随素数改变，仍只能覆盖 \(O(G^9\sqrt X)\) 个参数至 \(X\)，其中 \(G\) 是固定辅助群阶。对更高固定二次幂分类也有较弱幂次界。这说明该分组不支持任意素数上的通用构造，不是非存在定理。

**时间错位 19。** [八点进位](notes/direct27half.md)进一步排除偏移和非零的 3840 组，合计覆盖该时间错位全部 4096 组相对偏移。[原矩阵复核](checks/direct27bridge.json)表明其余 26 个错位不满足同一四对恒差分条件。另见[近期论文方法筛查](literature/openai-anthropic-math-tools-2026-12.md)。

## 复核

在本工作区根目录执行：

```powershell
python -B -X utf8 hadamard/checks/moment_lift.py
python -B -X utf8 hadamard/checks/parity_moments.py
python -B -X utf8 hadamard/checks/colour_lift.py
python -B -X utf8 hadamard/checks/colour_rank.py
python -B -X utf8 hadamard/checks/path_colours.py
python -B -X utf8 hadamard/checks/klein860.py
python -B -X utf8 hadamard/checks/cycle860.py
python -B -X utf8 hadamard/checks/five16.py
python -B -X utf8 hadamard/checks/edge16.py
python -B -X utf8 hadamard/checks/check16.py
python -B -X utf8 hadamard/checks/direct27cert.py
python -B -X utf8 hadamard/checks/core432.py
python -B -X utf8 hadamard/checks/corecode.py
python -B -X utf8 hadamard/checks/direct27four.py
python -B -X utf8 hadamard/checks/direct27audit.py
python -B -X utf8 hadamard/checks/direct27shift.py
python -B -X utf8 hadamard/checks/direct27carry.py
python -B -X utf8 hadamard/checks/direct27top.py
python -B -X utf8 hadamard/checks/plane25_groups.py
python -B -X utf8 hadamard/checks/plane25_count.py
python -B -X utf8 hadamard/checks/three27.py
python -B -X utf8 hadamard/checks/ternary_count.py
python -B -X utf8 hadamard/checks/frame16.py
python -B -X utf8 hadamard/checks/code_lattice.py
python -B -X utf8 hadamard/checks/shell3.py
python -B -X utf8 hadamard/checks/cyclic_rows.py
python -B -X utf8 hadamard/checks/cyclic_chart.py
python -B -X utf8 hadamard/checks/shell4.py
python -B -X utf8 hadamard/checks/cycle_shell.py
python -B -X utf8 hadamard/checks/shadow_distance.py
python -B -X utf8 hadamard/checks/shadow_positive.py
python -B -X utf8 hadamard/checks/shadow_five.py
python -B -X utf8 hadamard/checks/last_rows.py
python -B -X utf8 hadamard/checks/border12.py
python -B -X utf8 hadamard/checks/quotients3452.py
python -B -X utf8 hadamard/checks/walsh32.py
python -B -X utf8 hadamard/checks/frame32.py
python -B -X utf8 hadamard/checks/three32.py
python -B -X utf8 hadamard/checks/frame124.py
python -B -X utf8 hadamard/checks/units860.py
python -B -X utf8 hadamard/checks/seven860.py
python -B -X utf8 hadamard/checks/merge143.py
python -B -X utf8 hadamard/checks/check213.py
python -B -X utf8 hadamard/checks/regular213.py
python -B -X utf8 hadamard/checks/check213.py 355
python -B -X utf8 hadamard/checks/regular355.py
python -B -X utf8 hadamard/checks/period.py
python -B -X utf8 hadamard/checks/general_tail.py
python -B -X utf8 hadamard/checks/verify.py
python -B -X utf8 hadamard/checks/local_rank.py
python -B -X utf8 hadamard/checks/blocks.py
python -B -X utf8 hadamard/checks/pairs.py
python -B -X utf8 hadamard/checks/split.py
python -B -X utf8 hadamard/checks/midpoint.py
python -B -X utf8 hadamard/checks/quarters.py
python -B -X utf8 hadamard/checks/ledger.py
python -B -X utf8 hadamard/checks/overlay.py
python -B -X utf8 hadamard/checks/parity.py
python -B -X utf8 hadamard/checks/frequency.py
python -B -X utf8 hadamard/checks/mixed_tail.py
```

[Lean 脚本](checks/verify.py)固定 Lean 4.22.0、Mathlib `79e94a093aff4a60fb1b1f92d9681e407124c2ca`，使用工作区 `.tooling` 中已编译的依赖，在 `tmp` 下的新目录生成项目对象。[核验记录](checks/lean.json)列出各命令、退出码、声明依赖及哈希。记录覆盖 49 个文件、395 条定理声明；本次 `--extend` 复用 48 份源码及对象哈希匹配的记录，重新编译 `SparseCover.lean` 的 10 条声明。不带 `--extend` 则全部重编。素幂根纤维分类、完整圆分分解和 Newton 局部提根程序尚未形式化。

* [前缀界局部步骤](lean/PrefixBound.lean)、[行和及信息集](lean/OddShells.lean)、[双命中](lean/Spacing.lean)、[四次和与正交](lean/SliceSpacing.lean)、[中心矩](lean/SliceBounds.lean)、[稀疏覆盖](lean/SparseCover.lean)、[八点进位局部引理](lean/DirectHalf.lean)。
* [四类长边的 Gram 传递](lean/DirectTransfer.lean)、[负固定四元组的奇偶和正交](lean/FixedQuartet.lean)。
* [满周期行](lean/CyclicRows.lean)、[四次层](lean/QuarticShell.lean)、[循环差分](lean/CycleShell.lean)、[距离多项式](lean/ShadowDistance.lean)、[带重数的删除计数](lean/ShadowPositive.lean)。
* [四色定号与进位](lean/ColourLift.lean)、[五阶作用的纤维界](lean/FiveFiber.lean)。
* [边框](lean/Border.lean)、[十一阶乘子](lean/Fiber23.lean)、[13 元纤维](lean/Fiber13.lean)、[奇层计数及补行](lean/OddLayers.lean)、[三次层秩界](lean/CubicShell.lean)。
* [混合投影](lean/Lift.lean)、[周期局部推理](lean/Period.lean)、[四函数拼装](lean/Regular.lean)、[一般末位的局部推理](lean/GeneralTail.lean)、[同步、间隔与 Gram 推论](lean/Band.lean)、[抽象通道与差分](lean/TwoDirections.lean)、[宽度不等式](lean/Widths.lean)、[早期换行数值界](lean/RepairBounds.lean)、[余项同余](lean/Residual.lean)、[张量放大](lean/Split.lean)、[四等份整数表](lean/QuarterTable.lean)、[移位正规化](lean/ShiftBounds.lean)、[奇偶终点](lean/QuarterParity.lean)、[单频权重与配对](lean/Frequency.lean)、[末位分块不等式](lean/Tail.lean)。

未形式化具体卷积、完整周期计数与缺行定理、theta 变换、根系和轨道分类、判别式推导、有限枚举或 Hadamard 猜想。`merge143.py` 只检查现有记录，[重新生成的步骤](notes/six143.md)包括另行编译 C++ 程序。

[局部秩脚本](checks/local_rank.py)用整数子式的最大公因子检验指定集合在所有奇特征下的秩，[计算记录](checks/local_rank.json)列出每个素数和大小。[小块脚本](checks/blocks.py)使用 NumPy 整数运算，[掩码记录](checks/blocks.json)只涉及列出的有限参数。[双余项脚本](checks/pairs.py)及[记录](checks/pairs.json)枚举 4,096 种掩码三元组，检验指定同余条件。实验不能替代一般证明。
