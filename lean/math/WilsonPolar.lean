import math.WilsonCayley

/-!
# The nearest unitary matrix

Almost every matrix M has exactly one nearest unitary matrix `near M`. It is the unitary matrix U
with the largest inner product ⟪U,M⟫ (`Peak`). The largest inner product is a Lipschitz function of
M, so it has a derivative at almost every M (Rademacher), and the derivative determines U. For the
same reason `near` is a measurable function. From the uniqueness it follows that

  near (u M v) = u (near M) v      and      near M* = (near M)⁻¹

for unitary u and v. The distance of `near M` from 1 is at most twice the distance of M from 1.
-/

set_option autoImplicit false

namespace Theory.WilsonPolar
open MeasureTheory Theory.WilsonCayley Theory.WilsonFrobenius
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The peak of a compact set -/

section
variable {V U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : U → V)

/-- The point u is the only one whose image has the largest inner product with M. -/
def Peak (M : V) (u : U) : Prop := ∀ v, v ≠ u → ⟪ι v,M⟫_ℝ < ⟪ι u,M⟫_ℝ

variable {ι}

theorem Peak.unique {M : V} {u v : U} (h : Peak ι M u) (k : Peak ι M v) : u = v := by
  by_contra q
  exact lt_asymm (h v (Ne.symm q)) (k u q)

theorem Peak.le {M : V} {u : U} (h : Peak ι M u) (v : U) : ⟪ι v,M⟫_ℝ ≤ ⟪ι u,M⟫_ℝ := by
  by_cases q : v = u
  · rw [q]
  · exact (h v q).le

variable (ι) in
/-- The largest inner product. -/
def top (M : V) : ℝ := ⨆ u, ⟪ι u,M⟫_ℝ

variable [TopologicalSpace U] [CompactSpace U] [Nonempty U]

theorem exists_max (c : Continuous ι) (M : V) :
    ∃ u, top ι M = ⟪ι u,M⟫_ℝ ∧ ∀ v, ⟪ι v,M⟫_ℝ ≤ ⟪ι u,M⟫_ℝ := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (f := fun u => ⟪ι u,M⟫_ℝ) (c.inner continuous_const).continuousOn
  have h (v : U) : ⟪ι v,M⟫_ℝ ≤ ⟪ι u,M⟫_ℝ := hu (Set.mem_univ v)
  exact ⟨u,le_antisymm (ciSup_le h) (le_ciSup (f := fun u => ⟪ι u,M⟫_ℝ)
    ⟨_,Set.forall_mem_range.mpr h⟩ u),h⟩

theorem top_lipschitz (c : Continuous ι) : ∃ K, LipschitzWith K (top ι) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨_,LipschitzWith.of_le_add_mul' C fun x y => ?_⟩
  obtain ⟨u,hu,_⟩ := exists_max c x
  obtain ⟨v,hv,k⟩ := exists_max c y
  rw [hu,hv,dist_eq_norm]
  have a : ⟪ι u,x⟫_ℝ = ⟪ι u,y⟫_ℝ + ⟪ι u,x-y⟫_ℝ := by
    rw [inner_sub_right]
    ring
  have b := (real_inner_le_norm (ι u) (x-y)).trans
    (mul_le_mul_of_nonneg_right (hC u (Set.mem_univ u)) (norm_nonneg _))
  linarith only [a,b,k u]

/-- The derivative of the largest inner product is the point where it is attained. -/
theorem top_deriv {M : V} (d : DifferentiableAt ℝ (top ι) M) (c : Continuous ι) {u : U}
    (hu : top ι M = ⟪ι u,M⟫_ℝ) : fderiv ℝ (top ι) M = innerSL ℝ (ι u) := by
  have low (A : V) : ⟪ι u,A⟫_ℝ ≤ top ι A := by
    obtain ⟨v,hv,k⟩ := exists_max c A
    rw [hv]
    exact k u
  have m : IsLocalMin (fun A => top ι A - innerSL ℝ (ι u) A) M :=
    Filter.Eventually.of_forall fun A => by
      change top ι M - ⟪ι u,M⟫_ℝ ≤ top ι A - ⟪ι u,A⟫_ℝ
      rw [hu,sub_self]
      exact sub_nonneg.mpr (low A)
  exact sub_eq_zero.mp (m.hasFDerivAt_eq_zero (d.hasFDerivAt.sub (innerSL ℝ (ι u)).hasFDerivAt))

/-- **The peak is a measurable function, and it exists almost everywhere.** -/
theorem exists_near [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace U]
    [BorelSpace U] (c : Continuous ι) (inj : Function.Injective ι) (h0 : ∀ u, ι u ≠ 0) (o : U) :
    ∃ near : V → U, Measurable near ∧ (∀ M, near M = o ∨ Peak ι M (near M)) ∧
      ∀ s : V, ∀ᵐ n : V, Peak ι (s + (2:ℝ) • n) (near (s + (2:ℝ) • n)) := by
  classical
  let κ (u : U) : V →L[ℝ] ℝ := innerSL ℝ (ι u)
  have cκ : Continuous κ := (innerSL ℝ).continuous.comp c
  have iκ : Function.Injective κ := fun u v h => inj (innerSL_inj.mp h)
  let near (M : V) : U := Function.extend κ id (fun _ => o) (fderiv ℝ (top ι) M)
  have good {M : V} (d : DifferentiableAt ℝ (top ι) M) : Peak ι M (near M) := by
    obtain ⟨u,hu,k⟩ := exists_max c M
    have e : near M = u := by
      change Function.extend κ id (fun _ => o) (fderiv ℝ (top ι) M) = u
      rw [top_deriv d c hu]
      exact iκ.extend_apply id _ u
    rw [e]
    refine fun v hv => lt_of_le_of_ne (k v) fun q => hv (iκ ?_)
    exact (top_deriv d c (hu.trans q.symm)).symm.trans (top_deriv d c hu)
  refine ⟨near,?_,fun M => ?_,fun s => ?_⟩
  · exact ((cκ.isClosedEmbedding iκ).measurableEmbedding.measurable_extend measurable_id
      measurable_const).comp (measurable_fderiv ℝ (top ι))
  · by_cases d : DifferentiableAt ℝ (top ι) M
    · exact Or.inr (good d)
    left
    change Function.extend κ id (fun _ => o) (fderiv ℝ (top ι) M) = o
    rw [fderiv_zero_of_not_differentiableAt d]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨u,hu⟩
    refine h0 u (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
    exact congrArg (fun L : V →L[ℝ] ℝ => L (ι u)) hu
  · obtain ⟨K,hK⟩ := top_lipschitz c
    have a := hK.ae_differentiableAt (μ := (volume : Measure V))
    rw [ae_iff] at a
    refine measure_mono_null
      (t := ((2:ℝ) • ·) ⁻¹' ((s + ·) ⁻¹' {M | ¬DifferentiableAt ℝ (top ι) M}))
      (fun n hn d => hn (good d)) ?_
    rw [Measure.addHaar_preimage_smul volume two_ne_zero,measure_preimage_add,a,mul_zero]

end

/-! ## Unitary matrices -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

scoped instance matMeasurable : MeasurableSpace (Matrix N N ℂ) := borel _

scoped instance matBorel : BorelSpace (Matrix N N ℂ) := ⟨rfl⟩

/-- The Borel sets of the Frobenius norm. -/
scoped instance normBorel : @BorelSpace (Matrix N N ℂ)
    (SeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) matMeasurable :=
  ⟨rfl⟩

/-- The unitary matrix u is the only nearest one to M. -/
def Best (M : Matrix N N ℂ) (u : Uni N) : Prop := Peak (fun u : Uni N => (u : Matrix N N ℂ)) M u

theorem inner_mul_mul (u v x : Uni N) (M : Matrix N N ℂ) : ⟪(x : Matrix N N ℂ),u * M * v⟫_ℝ =
    ⟪((u⁻¹ * x * v⁻¹ : Uni N) : Matrix N N ℂ),M⟫_ℝ := by
  rw [Submonoid.coe_mul,Submonoid.coe_mul,inner_mul_right,inner_mul_left,coe_inv,coe_inv,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem inner_star (x : Uni N) (M : Matrix N N ℂ) :
    ⟪(x : Matrix N N ℂ),Mᴴ⟫_ℝ = ⟪((x⁻¹ : Uni N) : Matrix N N ℂ),M⟫_ℝ := by
  rw [inner_def,inner_def,coe_inv,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm,
    ← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,Matrix.trace_mul_comm]
  exact Complex.conj_re _

theorem Best.mul {M : Matrix N N ℂ} {w : Uni N} (h : Best M w) (u v : Uni N) :
    Best ((u : Matrix N N ℂ) * M * (v : Matrix N N ℂ)) (u * w * v) := by
  intro x hx
  dsimp only
  rw [inner_mul_mul,inner_mul_mul]
  have e : u⁻¹ * (u * w * v) * v⁻¹ = w := by group
  rw [e]
  refine h _ fun q => hx ?_
  rw [← q]
  group

theorem Best.star {M : Matrix N N ℂ} {w : Uni N} (h : Best M w) : Best Mᴴ w⁻¹ := by
  intro x hx
  dsimp only
  rw [inner_star,inner_star,inv_inv]
  exact h _ fun q => hx (by rw [← q,inv_inv])

section
variable [Nonempty N]

theorem uni_ne_zero (u : Uni N) : (u : Matrix N N ℂ) ≠ 0 := fun h => by
  have a := norm_uni_sq u
  rw [h,norm_zero] at a
  exact Fintype.card_ne_zero (α := N) (Nat.cast_eq_zero (R := ℝ).mp (by rw [← a]; ring))

variable (N) in
theorem near_exists : ∃ near : Matrix N N ℂ → Uni N, Measurable near ∧
    (∀ M, near M = 1 ∨ Best M (near M)) ∧ ∀ s : Matrix N N ℂ,
      ∀ᵐ n : Matrix N N ℂ, Best (s + (2:ℝ) • n) (near (s + (2:ℝ) • n)) :=
  exists_near (ι := fun u : Uni N => (u : Matrix N N ℂ)) (by exact continuous_subtype_val)
    Subtype.val_injective uni_ne_zero 1

/-- The nearest unitary matrix. If it is not unique, this is the matrix 1. -/
def near : Matrix N N ℂ → Uni N := (near_exists N).choose

theorem near_meas : Measurable (near (N := N)) := (near_exists N).choose_spec.1

theorem near_cases (M : Matrix N N ℂ) : near M = 1 ∨ Best M (near M) :=
  (near_exists N).choose_spec.2.1 M

/-- Almost every matrix has only one nearest unitary matrix. -/
theorem near_best (s : Matrix N N ℂ) :
    ∀ᵐ n : Matrix N N ℂ, Best (s + (2:ℝ) • n) (near (s + (2:ℝ) • n)) :=
  (near_exists N).choose_spec.2.2 s

/-- The nearest unitary matrix commutes with unitary matrices. -/
theorem near_mul {M : Matrix N N ℂ} (u v : Uni N) (h : Best M (near M))
    (k : Best ((u : Matrix N N ℂ) * M * (v : Matrix N N ℂ))
      (near ((u : Matrix N N ℂ) * M * (v : Matrix N N ℂ)))) :
    near ((u : Matrix N N ℂ) * M * (v : Matrix N N ℂ)) = u * near M * v := k.unique (h.mul u v)

theorem near_star {M : Matrix N N ℂ} (h : Best M (near M)) (k : Best Mᴴ (near Mᴴ)) :
    near Mᴴ = (near M)⁻¹ := k.unique h.star

/-- The nearest unitary matrix is at most twice as far from 1 as M. -/
theorem near_dist (M : Matrix N N ℂ) : ‖(near M : Matrix N N ℂ) - 1‖ ≤ 2 * ‖M - 1‖ := by
  rcases near_cases M with h | h
  · rw [h,Submonoid.coe_one,sub_self,norm_zero]
    positivity
  have a := h.le 1
  have b : ‖(near M : Matrix N N ℂ) - M‖ ≤ ‖((1 : Uni N) : Matrix N N ℂ) - M‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_uni_sq,norm_uni_sq]
    linarith only [a]
  rw [Submonoid.coe_one,norm_sub_rev 1 M] at b
  have c := norm_add_le ((near M : Matrix N N ℂ) - M) (M - 1)
  rw [sub_add_sub_cancel] at c
  linarith only [b,c]

end

end

end
end Theory.WilsonPolar
