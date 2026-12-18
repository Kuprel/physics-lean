import math.LocalVacuumCyclicity

/-!
# Local vacuum cyclicity from bounded laboratory sources

The clearance of an interior source can shrink when the source is
translated. A finite word retains a common positive margin. For weak
additivity the generators are ordinary conjugated operations. They
carry independent displacements and act on arbitrary input vectors.
-/
namespace Theory
noncomputable section
open TranslationSpectrum LocalVacuumCyclicity CyclicIsometry
open scoped InnerProductSpace

variable {P H B I J K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Data P H} {d : B → StrongDual ℝ P} {A : I → H →L[ℂ] H}
  {localOps : J → H →L[ℂ] H} {lab : K → H →L[ℂ] H} {Ω : H}

namespace InteriorReadings
def travel (D : Data P H) (d : B → StrongDual ℝ P) :
    List (B × ℝ) → H → H
  | [],x => x
  | (b,t)::w,x => D.T (t • d b) (travel D d w x)

def undo (s : List (B × ℝ)) := s.reverse.map (fun p => (p.1,-p.2))

def run (D : Data P H) (d : B → StrongDual ℝ P) (A : I → H →L[ℂ] H) :
    List (List (B × ℝ) × I) → H → H
  | [],v => v
  | (s,i)::xs,v => travel D d s (A i (travel D d (undo s) (run D d A xs v)))

variable {room : J → ℝ}
  (unit : ∃ i, A i = 1)
  (source : ∀ i, ∃ j, localOps j = A i ∧ 0 < room j)
  (combine : ∀ j k, ∃ l, localOps l = (localOps j).comp (localOps k) ∧
    min (room j) (room k) ≤ room l)
  (transport : ∀ j b (t : ℝ), |t| < room j → ∃ k, room j - |t| ≤ room k ∧
    ∀ v, D.T (t • d b) (localOps j v) = localOps k (D.T (t • d b) v))
  (stationary : ∀ b (t : ℝ), D.T (t • d b) Ω = Ω)

include unit source in
/-- The identity in the source alphabet already provides an idle
operation with positive room. -/
theorem idle : ∃ j, localOps j = 1 ∧ 0 < room j := by
  obtain ⟨i,e⟩ := unit
  simpa only [e] using source i

include unit source combine transport stationary in
theorem margin (w : List (B × I)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℕ → ℝ, (∀ n, |t n| < r) →
    ∃ j, r ≤ room j ∧ product D d A Ω w t = localOps j Ω := by
  induction w with
  | nil =>
    obtain ⟨j,hj,r⟩ := idle (A := A) unit source
    exact ⟨room j,r,fun _ _ => ⟨j,le_rfl,by rw [product,hj]; rfl⟩⟩
  | cons bi w ih =>
    obtain ⟨b,i⟩ := bi
    obtain ⟨r,hr,fits⟩ := ih
    obtain ⟨j,hj,hroom⟩ := source i
    let δ := min (room j) r / 2
    have hδ : 0 < δ := half_pos (lt_min hroom hr)
    have m : 2 * δ ≤ room j := by dsimp [δ]; linarith [min_le_left (room j) r]
    have n : 2 * δ ≤ r := by dsimp [δ]; linarith [min_le_right (room j) r]
    refine ⟨δ,hδ,fun t ht => ?_⟩
    obtain ⟨k,hk,e⟩ := fits (fun n => t (n+1)) (fun a => (ht (a+1)).trans_le (by linarith))
    obtain ⟨l,hl,hsize⟩ := combine j k
    have size : 2 * δ ≤ room l := (le_min m (n.trans hk)).trans hsize
    obtain ⟨q,hq,shift⟩ := transport l b (t 0) (by linarith [ht 0])
    refine ⟨q,by linarith [ht 0],?_⟩
    have z := shift Ω
    rw [stationary,hl,ContinuousLinearMap.comp_apply,hj] at z
    rw [product,e]
    exact z

include unit source combine transport stationary in
theorem fits : Fits D d A Ω localOps := by
  intro w
  obtain ⟨r,hr,h⟩ := margin unit source combine transport stationary w
  refine ⟨r,hr,fun t ht => ?_⟩
  obtain ⟨j,_,e⟩ := h t ht
  exact ⟨j,e⟩

variable [Nonempty B] (dense : ∀ k, lab k Ω ∈ (Submodule.span ℂ
      (Set.range (fun w => run D d A w Ω))).topologicalClosure)
    (global : Total (fun k => lab k Ω))

include unit dense global in
theorem generates : Generates D d A Ω := by
  intro x hx
  let N := Submodule.span ℂ (Set.range (fun q : List (B × I) × (ℕ → ℝ) =>
    product D d A Ω q.1 q.2))
  have close (b : B) (t : ℝ) (i : I) (y : H) (hy : y ∈ N) :
      D.T (t • d b) (A i y) ∈ N := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨⟨w,u⟩,rfl⟩ := h
      exact Submodule.subset_span ⟨((b,i)::w,fun n => Nat.casesOn n t u),rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add,map_add]; exact N.add_mem ha hb
    | smul r _ _ ha => rw [map_smul,map_smul]; exact N.smul_mem r ha
  obtain ⟨i₀,e⟩ := unit
  have travel_mem (s : List (B × ℝ)) (y) (hy : y ∈ N) : travel D d s y ∈ N := by
    induction s with
    | nil => exact hy
    | cons p s h =>
      obtain ⟨b,t⟩ := p
      simpa [travel,e] using close b t i₀ _ h
  have run_mem (s) : run D d A s Ω ∈ N := by
    induction s with
    | nil => exact Submodule.subset_span ⟨([],fun _ => 0),rfl⟩
    | cons p s h =>
      obtain ⟨u,i⟩ := p
      obtain ⟨b⟩ := ‹Nonempty B›
      apply travel_mem
      simpa only [zero_smul,D.zero] using close b 0 i _ (travel_mem (undo u) _ h)
  have vanish : N ≤ (innerSL ℂ x).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    change ⟪x,product D d A Ω q.1 q.2⟫_ℂ = 0
    rw [← inner_conj_symm,hx q,map_zero]
  apply global
  intro k
  have h : lab k Ω ∈ (innerSL ℂ x).ker :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun w => vanish (run_mem w)))
      (innerSL ℂ x).isClosed_ker (dense k)
  exact inner_eq_zero_symm.mp (LinearMap.mem_ker.mp h)

/-- Any nonzero reference vector can be taken to a nonzero multiple
of any target by a bounded rank-one operator. -/
theorem total_operators (v : H) (hv : v ≠ 0) : Total (fun L : H →L[ℂ] H => L v) := by
  intro x hx
  have h := hx (InnerProductSpace.rankOne ℂ x v)
  dsimp only at h
  rw [InnerProductSpace.rankOne_apply,inner_smul_left] at h
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (by simpa only [map_eq_zero,inner_self_eq_zero] using hv))

end InteriorReadings
end
end Theory
