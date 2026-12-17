# Hadamard 矩阵：四块循环构造与局部障碍

2026-12-17 研究快照。这里研究四条符号序列的周期互补性，以及部分正交矩阵的补全。**没有证明 Hadamard 猜想，也没有构造或排除 3452 阶方阵。** 手证尚未经过外部同行评议，未确认优先权。

## 阅读顺序

1. [研究总览与复算命令](hadamard/README.md)：研究对象、结论和各分支的核验范围。
2. [奇数长度的局部障碍](hadamard/notes/sparse-cover.md)与[不交球计数](hadamard/notes/packing.md)：在行和及模 8 筛选后，估计靠改动少量输入坐标能到达整数互补组的比例。这不排除直接构造特定的互补组。
3. [3452 阶](hadamard/notes/order3452.md)：长度 863 的有限估计、构造尝试与未解决条件。[已知正例](hadamard/notes/proper-compressions.md)用于独立复核。
4. [文献与优先权](hadamard/literature/README.md)：已有结果与本研究的区别。第三方论文仅列出处，不随仓库分发。

## 复核

在仓库根目录运行，使用 Python 3.11 或更高版本，勿关闭断言。以下两项使用标准库，分别复算有限概率界和不交球数下界，会更新同名 JSON 记录。

```sh
python -B -X utf8 hadamard/checks/check_gap_863.py
python -B -X utf8 hadamard/checks/check_packing.py
```

[Lean 源码](hadamard/lean)只形式化了部分引理。[原核验记录](hadamard/checks/lean.json)保留源文件与对象哈希，命令中的本机根目录已替换成 `<workspace>`。这份记录不是独立重编。需要完整重编这些引理时，在 Windows 上将 Lean 4.22.0 放到 `.tooling/lean-4.22.0-windows`，将 Mathlib 的 Git 检出放到 `.tooling/as-formal/mathlib`，固定提交 `79e94a093aff4a60fb1b1f92d9681e407124c2ca` 并准备好已编译依赖。创建 `tmp` 目录后运行 `python -B -X utf8 hadamard/checks/verify.py`。工具链、编译缓存和临时对象未打包。
