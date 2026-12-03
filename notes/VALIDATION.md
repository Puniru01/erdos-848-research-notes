> 此页是较早候选的历史记录。当前版本及范围见 [current/VALIDATION.md](../current/VALIDATION.md)。

# 核验范围

发布时当前候选的 SHA-256 为 `08a6293781869e483d002168a5c71961cd0d45fe283cfa3f0cb1bc4e13d35d61`。整份源码的编译通过记录和独立内核复核通过记录均为尚无。整份候选已通过所附平台工具的本地静态检查。状态记录见 [candidate_status.json](../research-work/erdos-848/submission-candidate/candidate_status.json)。

## 可追溯的局部记录

下表记录原组件运行结果。发布前重新核对了对应源码的 SHA-256 与记录相符。耗时来自原 Windows 环境，部分运行期间存在其他并发 Lean 任务。

| 组件 | 编译记录 | 独立复核记录 | 证据 |
| --- | --- | --- | --- |
| BasisBridge848 | 通过，70.07 秒 | 通过，207.15 秒 | [JSON](../research-work/erdos-848/candidate/checked/BasisBridge848.json) |
| High1Port848 | 通过，112.45 秒 | 通过，160.48 秒 | [JSON](../research-work/erdos-848/candidate/checked/High1Port848.json) |
| High2Port | 通过，61.06 秒 | 通过，138.38 秒 | [JSON](../research-work/erdos-848/candidate/checked/High2Port.json) |
| SmallSieve848 | 通过，103.27 秒 | 通过，133.51 秒 | [编译](../research-work/erdos-848/compact-small-sieve/compile.json)、[复核](../research-work/erdos-848/compact-small-sieve/replay.json) |
| IntegerTheta848 | 通过，49.74 秒 | 本表未列通过记录 | [JSON](../research-work/erdos-848/candidate/checked/IntegerTheta848.json) |
| MiddleResidues848 | 通过，299.10 秒 | 本表未列通过记录 | [JSON](../research-work/erdos-848/candidate/checked/MiddleResidues848.json) |
| ColdCheck | 模块编译通过，86.552 秒 | 本表未列通过记录 | [coverage-run.json](../research-work/erdos-848/compact-prefix/coverage-run.json) |

组件通过记录的适用范围由模块及源码哈希确定。内联组装后的整份候选仍需要单独核验。

## 历史失败和超时

归档同时保留旧候选和局部组件的失败日志。例如 `candidate/checked/MiddleCount848.json` 记录了约 30 分钟的编译超时，`High3Port848.json` 记录了非零退出。`Candidate848.json`、`CandidatePrimeSum848.json` 与其历史目录对应的是各自不同哈希的旧候选。当前 1,744,011 字节文件的编译结果仍为未验证。

`candidate/STATUS.zh.md`、`compact-mask/inline/assembly.json` 和各目录的 README 是不同阶段的原始研究记录。当前候选的状态以文首的哈希及 `submission-candidate/candidate_status.json` 为准。

本次发布执行了文件完整性、上游 blob ID、源码与局部日志哈希对应关系及静态格式核对。暂停本地长检后，本次发布过程中执行的是材料整理与轻量核对。
