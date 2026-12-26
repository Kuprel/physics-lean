import math.CauchyComparison

/-!
# The union of all compatible Cauchy developments
-/
namespace Theory.CauchyEvolution
noncomputable section
open CausalPatches Set Filter Topology

variable {M Y : Type} [MetricSpace M]

def GermLocal (P : Law M Y) := ∀ p, ∀ u v : M → Y, u =ᶠ[𝓝 p] v → P p u → P p v

structure Development (S : Slicing M) (P : Law M Y) (a : ℝ) (d : M → Y) where
  U : Set M
  opened : IsOpen U
  down : ∀ p ∈ U, S.shadow a p ⊆ U
  field : M → Y
  solves : ∀ p ∈ U, P p field
  data : ∀ p ∈ U, S.t p = a → field p = d p

namespace Development
variable {S : Slicing M} {P : Law M Y} {d : M → Y} {a : ℝ} {p : M}

theorem near (D : Development S P a d) (hp : p ∈ D.U) : Near P D.field p :=
  (D.opened.eventually_mem hp).mono fun _ h => D.solves _ h

theorem agree (cmp : LocalComparison S P P (fun _ => True))
    (D E : Development S P a d) (hp : p ∈ D.U) (hq : p ∈ E.U) :
    D.field p = E.field p :=
  cmp.global (a:=a) (fun _ hr => D.near (D.down p hp hr))
    (fun _ hr => E.near (E.down p hq hr)) (fun _ _ => trivial)
    (fun _ hr ht => (D.data _ (D.down p hp hr) ht).trans (E.data _ (E.down p hq hr) ht).symm)

/-- The chosen field outside the union never enters the equation. -/
theorem maximal (loc : GermLocal P) (cmp : LocalComparison S P P (fun _ => True))
    (a : ℝ) (d : M → Y) :
    ∃ D : Development S P a d, ∀ E : Development S P a d, E.U ⊆ D.U := by
  classical
  let U := {p | ∃ D : Development S P a d, p ∈ D.U}
  have h (p) : p ∈ U → ∃ D : Development S P a d, p ∈ D.U := id
  let f := fun p => if hp : p ∈ U then (h p hp).choose.field p else d p
  have incl (D : Development S P a d) : D.U ⊆ U := fun _ hx => ⟨D,hx⟩
  have eq (D : Development S P a d) (p) (hp : p ∈ D.U) : D.field p = f p := by
    unfold f
    rw [dite_eq_left (incl D hp)]
    exact agree cmp D _ hp (h _ (incl D hp)).choose_spec
  refine ⟨⟨U,?_,?_,f,?_,?_⟩,incl⟩
  · exact isOpen_iff_mem_nhds.mpr fun p ⟨D,hp⟩ =>
      mem_of_superset (D.opened.mem_nhds hp) (incl D)
  · exact fun p ⟨D,hp⟩ => (D.down p hp).trans (incl D)
  · rintro p ⟨D,hp⟩
    exact loc p D.field f ((D.opened.eventually_mem hp).mono fun x hx => eq D x hx)
      (D.solves p hp)
  · rintro p ⟨D,hp⟩ e
    exact (eq D p hp).symm.trans (D.data p hp e)

theorem enlarge (D : Development S P a d) (loc : GermLocal P)
    (maximal : ∀ E : Development S P a d, E.U ⊆ D.U)
    {V : Set M} (ho : IsOpen V) (down : ∀ p ∈ V, S.shadow a p ⊆ D.U ∪ V)
    (v : M → Y) (law : ∀ p ∈ V, P p v)
    (data : ∀ p ∈ V, S.t p = a → v p = d p)
    (agree : ∀ p ∈ D.U, p ∈ V → D.field p = v p) : V ⊆ D.U := by
  classical
  let g := fun x => if x ∈ D.U then D.field x else v x
  have hg (x) (hx : x ∈ D.U) : D.field x = g x := (ite_eq_left hx).symm
  have hv (x) (hx : x ∈ V) : v x = g x := by
    unfold g
    split_ifs with l
    · exact (agree x l hx).symm
    rfl
  refine subset_union_right.trans (maximal ⟨D.U ∪ V,D.opened.union ho,?_,g,?_,?_⟩)
  · rintro p (h|h)
    · exact (D.down p h).trans subset_union_left
    exact down p h
  · rintro p (h|h)
    · exact loc _ _ _ ((D.opened.eventually_mem h).mono fun x hx => hg x hx) (D.solves p h)
    exact loc _ _ _ ((ho.eventually_mem h).mono fun x hx => hv x hx) (law p h)
  · rintro p (h|h) e
    · exact (hg p h).symm.trans (D.data p h e)
    exact (hv p h).symm.trans (data p h e)
end Development

end
end Theory.CauchyEvolution
