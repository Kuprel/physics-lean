import math.WilsonNoise

/-!
# A reverse variance bound for overlapping local sums

Under a product law the sum of the costs of resampling one coordinate
at a time is bounded by the degree times the variance. Here the degree
counts only the coordinates being resampled, and the summands can
overlap. The proof splits the sum into its conditional mean and
orthogonal remainder, removing one coordinate at a time.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
/-- Resampling an independent coordinate never enlarges the support. -/
theorem update_support (i : I) (a : LocalRatio D {i} {i})
    {s : Set I} {f : C(I → G,ℝ)} (h : Uses s f) :
    Uses s (resample μ D p {i} f) := by
  by_cases b : i ∈ s
  · have r : LocalRatio D {i} s :=
      fun x y e => a x y (e.mono (singleton_subset_iff.mpr b))
    exact resample_local μ D p Subset.rfl r h
  rw [resample_fixed μ D p _ (h.mono (show s ⊆ ({i} : Set I)ᶜ from by simpa))]
  exact h

theorem split_cost (i j : I) (a : LocalRatio D {j} {j}) (f : C(I → G,ℝ)) :
    let g := resample μ D p {i} f
    costOfUpdate μ D p {j} f =
      costOfUpdate μ D p {j} g + costOfUpdate μ D p {j} (f-g) := by
  intro g
  let v := covariance μ D p
  let R := resample μ D p {j}
  have y : Uses ({i} : Set I)ᶜ (R g) :=
    update_support μ p j a (resample_outside μ D p {i} f)
  have z : v.pair (R f) (R g) = v.pair (R g) (R g) :=
    (pair_preserved μ D p {j} f (resample_outside μ D p {j} g)).trans
      ((pair_preserved μ D p {i} f y).symm.trans
        (pair_preserved μ D p {j} g (resample_outside μ D p {j} g)).symm)
  have e (x) : costOfUpdate μ D p {j} x = v.pair x x - v.pair (R x) (R x) :=
    Form.projection_cost (orthogonal μ D p {j}) x
  have b : v.pair (f-g) (f-g) = v.pair f f - v.pair g g :=
    Form.projection_cost (orthogonal μ D p {i}) f
  rw [e,e,e,b,map_sub R]
  simp only [map_sub,LinearMap.sub_apply,v.symm (R g) (R f),z]
  ring


open scoped BigOperators

variable [DecidableEq I]

/-- The degree is measured in the active coordinates only. -/
def LocalSum (B : Finset I) (k : ℕ) (f : C(I → G,ℝ)) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Finset I) (φ : Fin n → C(I → G,ℝ)),
    (∀ j, Uses (s j) (φ j)) ∧ (∀ j, ((s j) ∩ B).card ≤ k) ∧ ∑ j, φ j = f

variable {i : I} {B : Finset I} {k : ℕ} {f : C(I → G,ℝ)}

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem LocalSum.project (a : LocalRatio D {i} {i})
    (e : LocalSum (insert i B) k f) :
    LocalSum B k (resample μ D p {i} f) := by
  obtain ⟨n,s,φ,u,d,rfl⟩ := e
  refine ⟨n,s,fun j => resample μ D p {i} (φ j),
    fun j => update_support μ p i a (u j),?_,(map_sum _ _ _).symm⟩
  intro j
  exact le_trans (Finset.card_le_card (Finset.inter_subset_inter
    (Finset.Subset.refl _) (Finset.subset_insert i B))) (d j)

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem LocalSum.lower (a : LocalRatio D {i} {i}) (e : LocalSum (insert i B) k f)
    (b : i ∉ B) :
    LocalSum B (k-1) (f - resample μ D p {i} f) := by
  obtain ⟨n,s,φ,u,d,rfl⟩ := e
  let R := resample μ D p {i}
  refine ⟨n,fun j => if i ∈ s j then s j else ∅,fun j => φ j - R (φ j),?_,?_,?_⟩
  · intro j
    dsimp only
    by_cases h : i ∈ s j
    · rw [if_pos h]
      intro x y h
      simp only [ContinuousMap.sub_apply,u j x y h, R,update_support μ p i a (u j) x y h]
    · have z : (↑(s j) : Set I) ⊆ ({i} : Set I)ᶜ := by simpa
      have t : R (φ j) = φ j := resample_fixed μ D p _ ((u j).mono z)
      rw [t,sub_self]
      exact fun _ _ _ => rfl
  · intro j
    dsimp only
    by_cases h : i ∈ s j
    · have z : s j ∩ insert i B = insert i (s j ∩ B) := by
        ext x
        by_cases w : x = i <;> simp [w,h]
      have l := d j
      rw [z,Finset.card_insert_of_notMem (by simp [b])] at l
      rw [if_pos h]
      omega
    simp [h]
  rw [Finset.sum_sub_distrib,← map_sum]




omit [Fintype I] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem LocalSum.outside (e : LocalSum B 0 f) : Uses (↑B)ᶜ f := by
  obtain ⟨n,s,φ,u,d,rfl⟩ := e
  intro x y b
  simp only [ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply u
  apply b.mono
  have z := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (d j))
  exact fun i h t => (Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr z)) h t

/-- Sum of expected conditional variances over the resampled links. -/
def influences (B : Finset I) (f : C(I → G,ℝ)) :=
  ∑ i ∈ B, costOfUpdate μ D p {i} f

theorem reverse_tensorization (a : ∀ i ∈ B, LocalRatio D {i} {i})
    (e : LocalSum B k f) :
    influences μ p B f ≤ k * (covariance μ D p).pair f f := by
  let V := covariance μ D p
  induction B using Finset.induction_on generalizing k f with
  | empty =>
    simp only [influences,Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (V.nonneg f)
  | @insert i B b ih =>
    cases k with
    | zero =>
      have z (j) (hj : j ∈ insert i B) : resample μ D p {j} f = f := by
        apply resample_fixed
        exact e.outside.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hj))
      rw [influences, Nat.cast_zero, zero_mul,Finset.sum_eq_zero]
      intro j hj
      simp [costOfUpdate,z j hj]
    | succ k =>
      have u := a i (Finset.mem_insert_self i B)
      have ha (j : I) (h : j ∈ B) := a j (Finset.mem_insert_of_mem h)
      let g := resample μ D p {i} f
      have x := ih ha (e.project μ p u)
      have y := ih ha (e.lower μ p u b)
      have z : influences μ p B f = influences μ p B g + influences μ p B (f-g) := by
        unfold influences
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => split_cost μ p i j (ha j hj) f
      have t : V.pair (f-g) (f-g) = V.pair f f - V.pair g g :=
        Form.projection_cost (orthogonal μ D p {i}) f
      rw [influences,Finset.sum_insert b]
      change V.pair (f-g) (f-g) + influences μ p B f ≤ _ * V.pair f f
      change influences μ p B g ≤ _ * V.pair g g at x
      change influences μ p B (f-g) ≤ _ * V.pair (f-g) (f-g) at y
      rw [z,Nat.cast_succ]
      rw [Nat.succ_sub_one] at y
      rw [Nat.cast_succ] at x
      linarith only [x,y,t,congrArg ((k:ℝ)*·) t]



omit [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem LocalSum.subtract {g : C(I → G,ℝ)} (e : LocalSum B k f) (b : Uses (↑B)ᶜ g) :
    LocalSum B k (f-g) := by
  classical
  obtain ⟨n,s,φ,u,d,rfl⟩ := e
  refine ⟨n+1,Fin.cons Bᶜ s,Fin.cons (-g) φ,?_,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,Finset.coe_compl]
      exact fun x y h => congrArg Neg.neg (b x y h)
    | succ j => exact u j
  · intro j
    cases j using Fin.cases with
    | zero => simp [show Bᶜ ∩ B = ∅ by ext; simp]
    | succ j => exact d j
  rw [Fin.sum_univ_succ]
  simp [sub_eq_add_neg,add_comm]

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [DecidableEq I] in
theorem influences_sub {g : C(I → G,ℝ)} (b : Uses (↑B)ᶜ g) :
    influences μ p B (f-g) = influences μ p B f := by
  apply Finset.sum_congr rfl
  intro i hi
  have z := resample_fixed μ D p {i} (b.mono
    (compl_subset_compl.mpr (singleton_subset_iff.mpr hi)))
  simp only [costOfUpdate,map_sub,z,sub_sub_sub_cancel_right]

theorem reverse_block (a : ∀ i ∈ B, LocalRatio D {i} {i})
    (e : LocalSum B k f) :
    influences μ p B f ≤ k * costOfUpdate μ D p B f := by
  have b := resample_outside μ D p B f
  rw [← influences_sub μ p b]
  exact reverse_tensorization μ p a (e.subtract b)


end
end Theory.WilsonResampling
