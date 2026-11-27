import FullQueue.RootedFrame
import FullQueue.Layout

namespace FullQueue

/-- A proof obligation, not a declared axiom: the final theorem must construct
this finite ordinary four-rainbow seed before using the normalization lemmas. -/
structure FourSeed where
  S : Type
  fintype : Fintype S
  frame : RootedFrame 3 S
  no_layout : ¬ HasQueueLayout frame.graph 3

def FourSeed.size (J : FourSeed) : Nat := @Fintype.card J.S J.fintype

end FullQueue
