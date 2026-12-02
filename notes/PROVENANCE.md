# 来源与本地贡献

当前候选的证明主体来自 Left to Solve，固定提交为 `fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9`。六份证明和三份归约的原文件及 Git blob ID 保存在 [compact-upstream](../research-work/erdos-848/alternatives/compact-upstream/)。归档核验程序逐项重算这些 blob ID。

原始归约与证明的贡献者包括 marcusbuffett、zzzfu411、minimumnz、wtho704、wezn、mattdorman，以及各文件头中列出的作者。相关筛法使用了 Deldor14 和 MacchaCat 的工作。上游还注明 Alex Chengyu Li、Mehtaab Sawhney 的数学工作，以及 Raymond Jung 与相关 AI 系统在筛法形式化中的贡献。逐项链接见保留的 [来源说明](../research-work/erdos-848/alternatives/PROVENANCE.md)。

本地工作集中于正整数闭区间与上游范围约定的连接、单文件组装、Lean 4.36.0 的 API 与类型适配、整数端点的素数对数和估计、共享高段素数表，以及小段筛表和着色证书的执行实现。当前归档保留这些改动的源码、生成脚本与局部核验记录。

侧聊原件与当前候选都在归档中。两者的差异完整保存在 [补丁](sidechat-to-current.patch)，仅涉及分块形式的 `checked_cold` 证明和 `global_mask_covers` 中的布尔等式转换。它们证明的引理声明与最终目标声明一致。

平台工具 `goldbach.py` 的来源仓库是 `CGandGameEngineLearner/goldbach-proofs`，其固定版本和工具哈希记录在 [PUBLICATION.json](../PUBLICATION.json)。所附平台工具执行静态检查时使用空的额外导入清单，候选的导入来自 Mathlib。

源码许可证为 Apache-2.0，来源文件原有署名均予保留。个人仓库由 Puniru01 发布，本地材料整理与移植由 Codex 协助完成。
