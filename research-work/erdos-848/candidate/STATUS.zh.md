# Erdős #848 本地核验记录

截至 2026 年 12 月 3 日，本地目标采用公开提案中的全体自然数版本。对每个 `N`，模 25 余 7 的正整数在区间 `[1, N]` 中构成合格集合，且其大小给出所有合格集合的上界。量词包括取相同元素的情形。线上目录仍列 `L-erdos-p848` 为 `working`，冻结声明的 SHA-256 字段为空。[公开提案](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7497)

证明主体移植自 Left to Solve 已公开核验的九份源码，来源版本为 `fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9`。本地修改包括接入正闭区间表述、修复取模等式、复用高段中的相同素数表，以及在整数处用有限素数对数和表达切比雪夫函数。逐文件来源和署名见上一级 `alternatives/PROVENANCE.md`。[上游结果](https://lefttosolve.com/p/Erdos848.erdos_848)

| 范围 | 本地结果 | 证据文件 |
| --- | --- | --- |
| 将各分支拼成公开上界的三层归约 | Lean 4.36.0 编译和 `leanchecker` 复核均通过 | `checked/BasisBridge848.json` |
| `N ≥ 2^2300` 的两个交叉剩余类计数 | 编译及独立复核均通过 | `checked/High2Port.json` |
| 整数处的素数对数和以及 `log 4 · N` 上界 | 编译通过 | `checked/IntegerTheta848.json` |
| 低段着色证书 | Python 复算两个素数积及全部 100 个检查点，逐一相符。原 Lean 数值检查的首、中、末三块通过抽检，其中中块另经独立复核 | `checked/prefix_values.json` 和 `../compact-prefix/Checkpoint*.json` |
| 原低段与中段的单线程本地编译 | 分别达到 30 分钟时限 | `checked/H1.json` 和 `checked/MiddlePort.json` |

`CandidatePrimeSum848.lean` 是本地完整命题的单文件候选。每次运行 `prepare_436.py --integer-theta` 会对生成的源码执行官方 `local_check_proof`。`check_436.py` 将本机 `.olean` 编译和独立 `leanchecker` 的实际结果记录到 `checked`，以源码 SHA-256 区分版本。平台另有正式的冻结声明匹配和独立核验程序。完整候选的结果应以与当前文件哈希一致的 `checked/CandidatePrimeSum848.json` 为准。
