# OpenAI 与 Anthropic 数学材料：对 3452 阶路线的筛查

检查日期：2026-12-16。GitHub 上的论文和形式化仓库是研究材料，不把仓库摘要或机器核验等同于独立同行评审。

## OpenAI：循环 Hadamard

官方目录第 179 组列有[配套 Lean 说明](https://github.com/openai/math/blob/main/lean/docs/179.md)。本次阅读论文第 3、4 节，未在本机重编该项目。

来源：[openai/math](https://github.com/openai/math)，[论文 PDF](https://github.com/openai/math/blob/main/preprints/The-circulant-Hadamard-conjecture-September-23-2026/paper.pdf)，稿件日期 2026-09-23。仓库 README 自述其文稿处于不同核验阶段，部分结果未形式化，且可能有问题；因此本文只提取证明方法，不据此确认其主张或优先权。

论文把循环正交性写成群环范数等式 \(hh^*=n\)，再对 \(C_4\times P\) 作特征分量投影。对每个奇素数 \(p\mid u\)，其圆分下降引理在 \(p\)-群阶的指数与标量范数的 \(p\)-进赋值同步时，反复投影并除以 \(p\)，得到局部比值余数为 1。随后用交错特征乘积把这些局部信息汇总为奇阶单位根。最后在同一个特征 2 局部环中使用
\[
\lambda_t(1+tL)=L\bmod\mathfrak m,\qquad
(1+tL)(1+tM)=1+t(L+M+tLM),
\]
把两个精确乘积的一阶项线性化；共同的符号系数给出矛盾。

### 对本项目的接口检查

* 可复用的代数工具是“一阶项映射” \(\lambda_t\)：它是 \(1+tO\to (O/\mathfrak m,+)\) 的群同态。现有 `direct27carry` 的模 4/模 8 进位式也是精确乘积或符号条件的低阶化；该工具提示应尽量把乘法约束保留为局部单位乘积，再统一映到同一个剩余域。但目前尚未从 3452 边框方程导出新的非平凡乘积恒等式，故这是方法类比，不是新约束。
* 四串的定义群为 \(C_{27}\times\mathbb F_2^4\)。核心含时间反射块，不能假定整阵与所有时间平移交换。由于 \(431\nmid432\)，四串定义群没有引理 3.1 所需的 431 主分量。四串给出的是自相关之和，不能把单串当作满足标量范数等式的元素。

因此，这篇论文提供了一个可精确定位的技巧和一个当前不满足的结构门槛；它既没有构造 3452 阶矩阵，也没有排除现有边框分支。

## OpenAI：最近的仓库更新

`openai/math` 的 `history.md` 将 2026-12-14 列为所见最近更新，新增主题是 Beal 猜想、强数等差进展及算术张量几何。该工具链处理高度与张量的算术比较，和现有模 4 核心/边框方程没有直接接口。仓库自述为模型研究输出集合、稿件核验程度不一；若要借用其个别论证，须回到论文逐条审查。

## Anthropic：近期论文与 Lean 工具

来源：[anthropics/formal-math](https://github.com/anthropics/formal-math)。仓库提交 Atom feed 显示，所见最新提交为 2026-12-02 的 Hilbert 空间不变子空间问题形式化；2026-11-30 加入四篇格与格密码论文的 Lean 形式化。

对本项目有用的是验证组织方式：把论文结论、精确 Lean 命题、证明实现和比较器输入分层；用 Comparator 对照陈述，并由 Lean 内核与独立 nanoda 内核复放；另列出偏离论文的形式化细节。它适合作为未来把 `DirectHalf` 的有限代数核心与未形式化的算子提取、枚举证书分开的审计模板。格密码算法和不变子空间结果本身没有导出 3452 阶构造条件。

该仓库的格论文使用 Lean 4.34.1/Mathlib `d13f23b7`，本项目固定 Lean 4.22.0/Mathlib `79e94a093aff`；不能直接把其项目对象或依赖配置搬入本地构建。

## 矩阵估计的实际强度

[12 月 14 日的同时赋值比较稿](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)第 1 页及定理 1.3 给出矩阵特例。对满秩方阵 \(A\) 的 Smith 因子 \(d_i\)，阶数 \(r\)，任意 \(\lambda>0\)，由算术几何平均直接得到
\[
\sum_p\log\frac r{\sum_i p^{-\lambda v_p(d_i)}}
\le \frac{\lambda}{r}\log|\det A|
\le \lambda\log(\|A\|_F/\sqrt r).
\]
最后一步对奇异值平方取平均。由[核心 Gram](../notes/core432.md)，
\(|\det A|=1724^{862}3452^2\)，且 \(r=\|A\|_F=1728\)。
所以左边至多为论文上界 \(\lambda\log1728\) 的一半。这条矩阵估计在现有 Gram 已知时不增加限制。
高阶张量的同时比较不在此结论范围内。

按独立核对陈述和实现的思路，[原矩阵复核](../notes/direct27half.md#6-原矩阵复核与方法边界)已完成。这里只在本地做整数核对，未运行外部 Comparator 或 nanoda。
