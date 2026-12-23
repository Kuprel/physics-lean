import math.WilsonPeel

/-!
# All slices between the rails

Let a transport not use the spatial links of the slices 1, …, T. Then the growth of the functions
of the slices 0 and 1 (`Limit.seed`) holds for the functions of all slices 0, …, T+1
(`Limit.ruled`), by the step from a link to its neighbour (`Limit.peel`).
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace
noncomputable section

/-! ## The plaquette above a link -/

section
variable [Extra]

/-- The link in the next slice. -/
def above (e : Cell) : Cell := moved (unit 0) e

theorem above_time (e : Cell) : (above e).1 0 = e.1 0 + 1 := by
  change (e.1 + unit 0) 0 = _
  simp [unit]

/-- The plaquette with a spatial link and its neighbour in the next slice. -/
def upright (e : Cell) (h : e.2 ≠ 0) : (Axis → ℤ) × Plane :=
  (e.1,⟨(0,e.2),Fin.pos_iff_ne_zero.mpr h⟩)

theorem mem_upright (e : Cell) (h : e.2 ≠ 0) : upright e h ∈ around unit e := by
  rw [mem_around]
  simp [Sides.links,grid,upright]

theorem face_upright {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
    (R : Colour G N) (e : Cell) (h : e.2 ≠ 0) (z : Cell → G) :
    R.trace ((grid unit).face (upright e h) (quiet z)) = R.trace (z e * (z (above e))⁻¹) := by
  have a : (grid unit).face (upright e h) (quiet z) = z (above e) * (z e)⁻¹ := by
    change quiet z (e.1,0) * (quiet z (above e) * ((quiet z (e.1 + unit e.2,0))⁻¹ *
      (quiet z (e.1,e.2))⁻¹)) = _
    rw [quiet_time z (e := (e.1,0)) rfl,quiet_time z (e := (e.1 + unit e.2,0)) rfl,
      quiet_space z (e := above e) h,quiet_space z (e := (e.1,e.2)) h,one_mul,inv_one,one_mul]
  rw [a,← R.inverse,mul_inv_rev,inv_inv]

/-- Only this plaquette contains the link and a spatial link in the next slice. -/
theorem upright_unique {p : (Axis → ℤ) × Plane} {e i : Cell} (he : e ∈ (grid unit).links p)
    (hi : i ∈ (grid unit).links p) (es : e.2 ≠ 0) (is : i.2 ≠ 0) (t : i.1 0 = e.1 0 + 1) :
    p = upright e es := by
  obtain ⟨w,⟨⟨j,k⟩,jk⟩⟩ := p
  change j < k at jk
  have k0 : k ≠ 0 := (Fin.zero_le j |>.trans_lt jk).ne'
  have uk : (unit k) 0 = 0 := by simp [unit,k0.symm]
  simp only [Sides.links,grid,Finset.mem_insert,Finset.mem_singleton] at he hi
  by_cases j0 : j = 0
  · subst j0
    have a : e = (w,k) := by
      rcases he with rfl | rfl | rfl | rfl
      · exact absurd rfl es
      · exfalso
        rcases hi with rfl | rfl | rfl | rfl <;> (simp_all [unit]; try omega)
      · exact absurd rfl es
      rfl
    subst a
    rfl
  exfalso
  have uj : (unit j) 0 = 0 := by simp [unit,Ne.symm j0]
  have b {i : Cell} (hi : i = (w,j) ∨ i = (w + unit j,k) ∨ i = (w + unit k,j) ∨ i = (w,k)) :
      i.1 0 = w 0 := by
    rcases hi with rfl | rfl | rfl | rfl
    · rfl
    · change (w + unit j) 0 = _
      rw [Pi.add_apply,uj,add_zero]
    · change (w + unit k) 0 = _
      rw [Pi.add_apply,uk,add_zero]
    rfl
  rw [b he,b hi] at t
  omega

end

/-! ## Induction over the slices -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)} {c : ℝ} {M : E}

omit [T2Space G] [Nonempty N] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  [FiniteDimensional ℝ E] in
theorem Ruled.mono [IsProbabilityMeasure P] {S T : Finset Cell} (s : Ruled R P Λ r c M T)
    (h : S ⊆ T) : Ruled R P Λ r c M S := fun g hg => s g (hg.mono h)

/-- One more slice. -/
theorem _root_.Theory.WilsonVacuum.Limit.ruled_up [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) {b : ℤ} (b0 : 1 ≤ b)
    (calm : Calm Λ b) (s : ∀ S : Finset Cell, (∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b) →
      Ruled R P Λ r c M S) (S : Finset Cell)
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b+1) : Ruled R P Λ r c M S := by
  classical
  suffices k : ∀ F : Finset Cell, (∀ i ∈ F, i.2 ≠ 0 ∧ i.1 0 = b+1) → ∀ L : Finset Cell,
      (∀ i ∈ L, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b) → Ruled R P Λ r c M (L ∪ F) by
    refine (k (S.filter fun i => i.1 0 = b+1) (fun i hi => ?_)
      (S.filter fun i => i.1 0 ≤ b) fun i hi => ?_).mono fun i hi => ?_
    · obtain ⟨m,t⟩ := Finset.mem_filter.mp hi
      exact ⟨(hS i m).1,t⟩
    · obtain ⟨m,t⟩ := Finset.mem_filter.mp hi
      exact ⟨(hS i m).1,(hS i m).2.1,t⟩
    obtain ⟨_,_,t⟩ := hS i hi
    rcases (show i.1 0 ≤ b ∨ i.1 0 = b+1 by omega) with t | t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,t⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t⟩)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _ L hL
    rw [Finset.union_empty]
    exact s L hL
  | insert q F _ ih =>
    intro hF L hL
    obtain ⟨qs,qt⟩ := hF q (Finset.mem_insert_self _ _)
    let e : Cell := (q.1 - unit 0,q.2)
    have es : e.2 ≠ 0 := qs
    have eq : above e = q := Prod.ext (sub_add_cancel _ _) rfl
    have et : e.1 0 = b := by
      have := above_time e
      rw [eq,qt] at this
      omega
    let L' : Finset Cell := L ∪ insert e
      ((nearby unit e).filter fun i => i.2 ≠ 0 ∧ i.1 0 ≤ b)
    have near {p : (Axis → ℤ) × Plane} (hp : p ∈ around unit e) {i : Cell}
        (hi : i ∈ (grid unit).links p) : b - 1 ≤ i.1 0 ∧ i.1 0 ≤ b + 1 := by
      have := links_close p hi ((mem_around unit e p).mp hp) 0
      omega
    have hL' : ∀ i ∈ L', i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ b := fun i hi => by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hL i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨es,by omega,by omega⟩
      obtain ⟨m,t,u⟩ := Finset.mem_filter.mp hi
      obtain ⟨p,hp,k⟩ := Finset.mem_biUnion.mp m
      have := near hp k
      exact ⟨t,by omega,u⟩
    have hF' : ∀ i ∈ F, i.2 ≠ 0 ∧ i.1 0 = b+1 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have k := h.peel hb hr a f (S := L' ∪ F) (e := e) (q := q) (p₀ := upright e es) (c := c)
      (M := M) (fun i hi => ?_) ?_ qs ?_ (et ▸ calm) (mem_upright e es)
      (fun z => by rw [face_upright,eq]) (fun p hp np i hi is => ?_) (ih hF' L' hL')
    · refine k.mono fun i hi => ?_
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact (hL' i hi).1
      exact (hF' i hi).1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · intro k
      have : q.1 0 = e.1 0 := congrArg (fun e : Cell => e.1 0) k
      omega
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,hi⟩,is,?_⟩)))
    by_contra! t
    have := near hp hi
    exact np (upright_unique ((mem_around unit e p).mp hp) hi es is (by omega))

/-- **The growth of all functions between the rails.** -/
theorem _root_.Theory.WilsonVacuum.Limit.ruled [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hb : 0 < β) (hr : 1 ≤ r) (a : Ahead Λ) (f : Faces r Λ Λ) (sp : Split P Λ r c M) (T : ℕ)
    (calm : ∀ t : ℤ, 1 ≤ t → t ≤ T → Calm Λ t) (S : Finset Cell)
    (hS : ∀ i ∈ S, i.2 ≠ 0 ∧ 0 ≤ i.1 0 ∧ i.1 0 ≤ T+1) : Ruled R P Λ r c M S := by
  induction T generalizing S with
  | zero =>
    refine fun g hg => h.seed hb hr a f sp (fun i hi => ?_) hg
    obtain ⟨p,q,t⟩ := hS i hi
    exact ⟨p,by push_cast at t; omega⟩
  | succ T ih =>
    refine h.ruled_up hb hr a f (b := T+1) (by omega) (calm _ (by omega) (by push_cast; rfl))
      (fun S hS => ih (fun t a b => calm t a (by push_cast; omega)) S hS) S fun i hi => ?_
    have := hS i hi
    push_cast at this
    exact this

end

end
end Theory.WilsonRail
