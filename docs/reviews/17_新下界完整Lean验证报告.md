# 新下界的完整 Lean 验证报告

最终验证状态：完整清洁复编和公理审计均已通过。

核验：6个辅助模块、108个主体模块；2060个 kernel-safe 自有数学声明；117个 Lean 源文件的禁用占位/公理/unsafe 词法扫描无命中。

正式结论是关于实际有限简单图、标准树分解和普通队列布局的无条件存在性定理：

```lean
theorem treewidth_queue_lower_bound (k : Nat) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      HasTreewidthAtMost G k ∧ ¬ HasQueueLayout G (k + 1)
```

这给出每个 k ≥ 3 的最坏情形下界 Q(k) ≥ k+2；k=3 时存在树宽至多3且不存在普通四队列布局的有限图。最终定理的输入只有 k 和 3≤k，没有 FourSeed、六轨输入、支撑性质、正规化或饱和储备等未证明前提。

## 正式源码与语义

- Full/FullQueue/MainLowerBound.lean：所有 k≥3 的主定理。
- Full/FullQueue/FiveQueueWitness.lean：无条件有限五队列见证和 k=3 基例。
- Full/FullQueue/Layout.lean：全局顶点位置注入、实际边的对称队列颜色，以及严格四端点嵌套禁则。
- Full/FullQueue/TreeDecomposition.lean：有限树袋、顶点/边覆盖、出现袋连通性和袋大小≤k+1的标准树分解。
- Full/FullQueue/ParentDecomposition.lean：加锥和有限不交复制确实将标准树宽至多增加1。

## 已闭合的承重链

1. 有限多色 Ramsey 提取和六份实际副本规范形。
2. 从真实布局得到单元权重与公共点容量，证明加权链高度界。
3. 固定有限饱和图及强储备，保持每次扩展后的诱导 k-tree 核心。
4. 内部复证二队列障碍，完整加锥放大，并无条件构造 FourSeed。
5. 核心私有边独立层归约；不将晚期辅助顶点的独立性当作假设。
6. 全部重层对排除；实际采用整批49子点与中央扇形匹配，将重边归约压到7个扩展批次。
7. 内部构造六轨2-tree，再构造17克隆的九邻轨3-tree核心，排除每顶点至多8个邻轨标签。
8. 四队列布局到单位权轨道布局的反证，构造实际有限普通五队列见证。
9. 完整普通队列加锥放大和标准树分解传播，归纳到全部 k≥3。

## 验证方式与可信边界

固定 Lean 4.19.0，提交 6caaee842e94；mathlib v4.19.0。依赖版本记录在 logs/full-dependency-pins.json。

最终清洁检查已删除且仅删除本项目自有模块可重建的 .olean 文件，再按依赖次序从源码编译6个 QueueAudit 模块、108个 FullQueue 模块、根模块和公理审计。依赖缓存与数学源码不在清理范围内。

公理审计遍历所有自有模块的 kernel-safe 数学声明，包括私有声明；按 Lean 的 isUnsafe/isPartial 标记排除编译器生成的运行时辅助产物。安全数学证明不能依赖这些 unsafe 产物。主定理另外独立执行 #print axioms。自有数学源码未使用 unsafe、sorry、admit、native_decide 或新增数学公理。

允许的逻辑基础仅为 propext、Classical.choice、Quot.sound；清洁检查日志与最终定理的独立公理输出一致，没有 sorryAx 或额外数学公理。

## 复现

在本 Lean验证 目录运行：

```powershell
.\Full\verify.ps1 -Clean
```

脚本使用目录内的固定工具链，并为中文路径创建空闲盘符的临时映射，结束时自动撤销。所有物理文件均留在用户指定的研究目录内。

证据：
- logs/full-clean-verification.log：完整清洁编译、公理审计和最终成功标记。
- logs/final-module-list.txt：全部自有模块清单。
- logs/final-source-sha256.json：正式源码和构建/审计脚本的 SHA-256。

## 与原纸面稿的区别

本次认证的是下界存在性结论。内部六轨核心和饱和图可大于纸面稿的精简构造；一般加锥采用4(r+1)+1份副本，未依赖原稿更紧的4r容量计数。未认证原稿指定见证的精确点数、最优副本数、已发表上界或文献首创性。未作外部发表或同行审稿声明。
