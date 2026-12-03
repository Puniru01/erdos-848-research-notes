# Erdős #848 的 Lean 移植候选与研究记录

本仓库保存截至 2026 年 12 月 3 日整理的 #848 单文件候选、来源材料、局部组件、生成脚本和核验日志。研究已暂停。

**当前候选已通过所附平台工具的本地静态检查。整份文件尚无编译通过记录，也尚无独立内核复核通过记录。** 当前文件为 1,744,011 字节，SHA-256 为 `08a6293781869e483d002168a5c71961cd0d45fe283cfa3f0cb1bc4e13d35d61`。部分组件的成功记录、旧版本报错和超时日志一并保留，记录的适用范围由各自的源码哈希确定。

本次发布是个人研究归档。平台正式证明提交状态为未提交。最后一次成功读取平台目录的时间为北京时间 2026-12-03 03:22，`L-erdos-p848` 当时处于 `working`，冻结声明哈希为空。候选定理暂名 `Erdos848Desk.proposed_target`，与未来冻结声明的匹配仍待核对。

## 从这里开始

- [当前单文件候选](research-work/erdos-848/submission-candidate/Erdos848SubmissionCandidate.lean)
- [候选大小、哈希与核验状态](research-work/erdos-848/submission-candidate/candidate_status.json)
- [核验范围和已有记录](notes/VALIDATION.md)
- [来源、作者与本地改动](notes/PROVENANCE.md)
- [侧聊原件到当前候选的两处修补](notes/sidechat-to-current.patch)
- [文件完整性清单](SHA256SUMS.json)

## 候选所陈述的命题

对每个自然数 $N$，令

$$
R_N=\{n\in\mathbb N:1\le n\le N,\ n\equiv7\pmod{25}\}.
$$

候选陈述 $R_N$ 满足对任意 $a,b\in R_N$，$ab+1$ 都含有非平凡的平方因子，并且任意具有相同性质的 $A\subseteq[1,N]$ 都满足 $|A|\le|R_N|$。量词包括 $a=b$。

上述内容是本仓库候选的目标陈述。其整份 Lean 证明的核验状态见文首与状态文件。

## 来源与改动

证明主体采用 Left to Solve 已公开的六份证明和三份归约，固定版本为 `fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9`。本地工作包括接入正整数闭区间表述、合并为单文件、适配 Lean 4.36.0 与锁定版 Mathlib、复用部分素数表，以及调整有限检查的分块和位掩码实现。已有作者署名、许可证和 NOTICE 均随材料保留。[上游固定版本](https://github.com/lefttosolve2/open-math-agents/tree/fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9)

侧聊交来的原件为 1,712,391 字节，其 SHA-256 为 `8dfacce8d6dbb54eafdc585a9d97e6df613b300be4b8c96c5ac5b5e5401d6af0`。原件及其状态文件保存在 `research-work/erdos-848/candidate/checked/history/submission-sidechat-8dfacce8/`。当前候选仅在该原件上合入两处已有修补。

- `checked_cold` 使用已有模块编译通过记录的分块证明。
- `global_mask_covers` 显式给出 `occursByte_marks` 所需的布尔等式。

候选目标声明与原件一致。两处修补后的整份文件仍待编译和独立内核复核。

## 核对归档

安装 Python 3 后，在仓库根目录运行以下命令，可核对文件 SHA-256、候选与原件的状态信息、九份上游文件的 Git blob ID，并对候选运行所附平台静态检查器。

```sh
python -B verify_archive.py --static
```

该命令检查归档完整性和静态格式。数学证明的完整核验需要另行运行 Lean 编译与独立内核复核。

环境记录使用 Lean `4.36.0`，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。原环境的 `lean-toolchain` 和 `lake-manifest.json` 保存在 `research-work/erdos-848-checkout/lean/`。若已有同版本 Lake 环境，可以在该环境内用 `lake env lean <候选文件绝对路径>` 尝试整份源码编译。独立内核复核还需要相应的核验工具和生成的模块。

`research-work/erdos-848/` 保留本地目录层次，方便比对历史脚本及日志。原研究脚本中的 `goldbach-work/`、官方 checkout 与构建缓存路径需要按自己的环境准备。生成脚本是研究过程的记录，当前候选应以状态文件中的哈希为准。

## 许可证

源码采用 Apache License 2.0，详见 [LICENSE](LICENSE)、[NOTICE](NOTICE) 与各来源文件的署名。上游九份原始文件、原许可证和原 NOTICE 保存在 `research-work/erdos-848/alternatives/compact-upstream/`。
