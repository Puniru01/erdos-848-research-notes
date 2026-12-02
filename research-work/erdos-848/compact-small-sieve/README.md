# 小素数平方因子

`SmallSieve848.lean` 生成 `SmallSieve848.smallRoots : List (ℕ × ℕ)` 和两个可直接调用的定理。

- `prime_has_root` 给定素数 `p ≤ 100000` 和 `p % 4 = 1`，得到一行 `(p, r)`，满足 `0 < r`、`r < p * p` 以及 `p * p ∣ r * r + 1`。
- `small_square_covered` 给定素数 `p ≤ 100000` 和 `p * p ∣ v * v + 1`，得到一行 `(p, r)`，满足 `v % (p * p) = r ∨ v % (p * p) = p * p - r`。这里的 `v` 没有大小限制。

证书按 `n = 5 + 4 i` 排列，分成 100 个长度为 250 的块，最后一个值为 100001。4,783 个素数位置存根，其余位置存一个小于 `n` 且大于 1 的因子。每块的 `rowsOK` 用内核求值检查根的同余式或因子的整除式。若 `n` 是素数，后一种情况不可能。对于两个模 `p²` 的根，`two_roots_mod` 对平方差分解，由奇素数 `p` 不能同时整除和与差推出两种剩余类。对模 4 的排除以及根数界沿用上游项目的初等引理。[Left to Solve 固定源码](https://github.com/lefttosolve2/open-math-agents/tree/fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9/proofs)

在本目录执行 `python build_small.py` 可从相邻的 `compact-prefix/diagonal-5000000-100000-witnesses.json` 重新生成单文件，并调用本地平台源码的静态检查。`python verify_small.py` 使用 Lean 4.36.0 和固定 mathlib 版本编译，将日志和退出状态写入 `compile.log`、`compile.json`。

本次编译退出码为 0，用时 103.27 秒。`python verify_small.py --replay-only` 核对源文件哈希后调用 `leanchecker -v SmallSieve848`，独立重放退出码为 0，用时 133.51 秒。`replay.json` 记录了源文件和 `.olean` 的 SHA-256。

对 `v ≤ 5000000`，一条正代表元大于上限的等差数列可直接滤除，因为 `v % (p * p) ≤ v`。`p = 5` 的两支正好给出 `7`、`18` 两类。按实际生成的数表计算，其余素数共有 600 条等差数列碰到此区间，涉及 413 个素数。
