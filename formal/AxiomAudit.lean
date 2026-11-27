import FullQueue
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

elab "#audit_full_queue" : command => do
  let env ← getEnv
  -- Compiler-only unsafe specializations and erased proof stubs are not
  -- mathematical declarations. Safe proofs cannot depend on those constants.
  -- Include every safe declaration from own modules, including private ones.
  let own := env.constants.fold (init := #[]) fun names name info =>
    let ownModule := match env.getModuleIdxFor? name with
      | none => false
      | some idx =>
        let modName := env.header.moduleNames[idx]!
        modName.toString.startsWith "FullQueue" || modName.toString.startsWith "QueueAudit"
    if ownModule && !info.isUnsafe && !info.isPartial then names.push name else names
  let action : CollectAxioms.M Unit := do
    for name in own do CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let bad := state.axioms.filter fun name => !allowed.contains name
  if !bad.isEmpty then
    throwError "Own declarations depend on unapproved axioms: {bad}"
  logInfo m!"Checked axiom dependencies of all {own.size} kernel-safe mathematical declarations from own modules."
  logInfo m!"Axioms: {state.axioms}"

#audit_full_queue
#check FullQueue.exists_two_seed
#check FullQueue.exists_four_seed
#check FullQueue.finite_treewidth_three_requires_four_queues
#check FullQueue.cone_copies_no_layout
#check FullQueue.NormalizedSample.constructed_seed_core_independence
#check FullQueue.finite_treewidth_three_requires_five_queues
#check FullQueue.treewidth_queue_lower_bound
#print FullQueue.QueueLayout
#print FullQueue.HasQueueLayout
#print FullQueue.TreeDecomposition
#print FullQueue.HasTreewidthAtMost
#print axioms FullQueue.exists_four_seed
#print axioms FullQueue.NormalizedSample.constructed_seed_core_independence
#print axioms FullQueue.finite_treewidth_three_requires_five_queues
#print axioms FullQueue.treewidth_queue_lower_bound

-- The final declaration above has only k and the hypothesis 3 <= k as inputs.
