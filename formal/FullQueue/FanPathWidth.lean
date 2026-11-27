import FullQueue.CellWidth
import FullQueue.FanObstruction
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace FullQueue.NormalizedSample

variable {P C : Type} {n q : Nat} {H : SimpleGraph (P ⊕ C)}
variable {L : QueueLayout (ParallelGraph H n) q} (D : NormalizedSample H L)

theorem fan_path_width (y : P) (zs : List P) (hlen : zs.length=7) (hNd : zs.Nodup)
    (hCenter : ∀ z ∈ zs, H.Adj (Sum.inl y) (Sum.inl z))
    (hChain : List.Chain' (fun u v : P => H.Adj (Sum.inl u) (Sum.inl v)) zs)
    (B : Nat) (hy : D.project (Sum.inl y)=B)
    (hProject : ∀ z ∈ zs, D.project (Sum.inl z)=B) : 2 ≤ D.width ⟨B,B⟩ := by
  classical
  let path : Fin 7 → P := fun i => zs.get (Fin.cast hlen.symm i)
  have hmem : ∀ i, path i ∈ zs := fun i => List.get_mem zs _
  have hpathinj : Function.Injective path := by
    intro i j h
    have hh := hNd.get_inj_iff.mp h
    exact Fin.ext (congrArg (fun z : Fin zs.length => z.val) hh)
  let f : Option (Fin 7) → P ⊕ C := fun v => match v with
    | none => Sum.inl y
    | some i => Sum.inl (path i)
  have hf : Function.Injective f := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some i => exact False.elim ((hCenter _ (hmem i)).ne h)
    | some i =>
      cases v with
      | none => exact False.elim ((hCenter _ (hmem i)).ne h.symm)
      | some j => exact congrArg some (hpathinj (Sum.inl.inj h))
  have hsucc : ∀ i j : Fin 7, i.val+1=j.val → H.Adj (Sum.inl (path i)) (Sum.inl (path j)) := by
    intro i j hij
    have hi : i.val < zs.length-1 := by rw [hlen]; have hj := j.isLt; omega
    have hc := (List.chain'_iff_get.mp hChain) i.val hi
    have hgeti : path i = zs.get ⟨i.val,by omega⟩ := by
      apply congrArg zs.get
      apply Fin.ext
      rfl
    have hgetj : path j = zs.get ⟨i.val+1,by omega⟩ := by
      apply congrArg zs.get
      apply Fin.ext
      change j.val=i.val+1
      omega
    rw [hgeti,hgetj]
    exact hc
  have hEdges : ∀ {u v}, fanGraph.Adj u v → H.Adj (f u) (f v) := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => exact False.elim h
      | some i => exact hCenter _ (hmem i)
    | some i =>
      cases v with
      | none => exact (hCenter _ (hmem i)).symm
      | some j =>
        rcases h with h | h
        · exact hsucc i j h
        · exact (hsucc j i h).symm
  have hProjects : ∀ v, D.project (f v)=B := by
    intro v
    cases v with
    | none => exact hy
    | some i => exact hProject _ (hmem i)
  obtain ⟨es,hr,hLen⟩ := forced_rainbow_of_no_layout fanGraph (D.rolePos ∘ f) 1
    fan_no_one_queue (D.rolePos_injective.comp hf)
  have hmapped := rainbow_map f D.rolePos es hEdges hr
  have hcell : D.CellRainbow ⟨B,B⟩ (es.map (fun e => (f e.1,f e.2))) := by
    refine ⟨hmapped,?_⟩
    intro e he
    obtain ⟨e',_,rfl⟩ := List.mem_map.mp he
    exact ⟨hProjects e'.1,hProjects e'.2⟩
  have hh := D.length_le_width hcell
  simpa only [List.length_map,hLen] using hh

end FullQueue.NormalizedSample
