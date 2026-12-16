import FromAxioms.HaarRotation

/-!
# Joint amplitude moments on the complex unit sphere

The average of a balanced monomial is a sum over all pairings between
the two lists. The rising factorial in the denominator comes from the
dimension and the degree of the factors not yet contracted.
-/
namespace FromAxioms.HaarWick
open HaarRotation InnerProductSpace MeasureTheory Module Finset
open scoped InnerProductSpace
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ}

def mon (a : Fin k → V) (z : V) := ∏ i, (innerSL ℂ (a i)) z

theorem smooth (a : Fin k → V) : ContDiff ℂ 1 (mon a) := by
  unfold mon
  fun_prop

theorem deriv (a : Fin k → V) (z v : V) : fderiv ℂ (mon a) z v =
    ∑ i, (∏ j ∈ univ.erase i, ⟪a j,z⟫_ℂ) * ⟪a i,v⟫_ℂ := by
  let l := fun t : ℂ => z + t • v
  have e : l 0 = z := by simp [l]
  have h : HasDerivAt l v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z
  have dl := (((smooth a).differentiable one_ne_zero) (l 0)).hasFDerivAt.comp_hasDerivAt 0 h
  rw [e] at dl
  have d (i : Fin k) := (innerSL ℂ (a i)).hasFDerivAt.comp_hasDerivAt 0 h
  have s := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => d i)
  simpa only [Function.comp_apply,e,innerSL_apply_apply,smul_eq_mul] using dl.unique s

theorem degree (a : Fin k → V) (z : V) : fderiv ℂ (mon a) z z = k * mon a z := by
  rw [deriv]
  simp only [Finset.prod_erase_mul _ _ (mem_univ _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mon,innerSL_apply_apply]

def omitAt (b : Fin (k+1) → V) (i : Fin (k+1)) (j : Fin k) := b (Equiv.swap 0 i j.succ)

theorem erased (b : Fin (k+1) → V) (z : V) (i : Fin (k+1)) :
    (∏ j ∈ univ.erase i, ⟪b j,z⟫_ℂ) = mon (omitAt b i) z := by
  let f := fun j => ⟪b j,z⟫_ℂ
  let g := fun j => if j = i then 1 else f j
  have h : (∏ j ∈ univ.erase i, f j) = ∏ j, g j := by
    rw [← mul_prod_erase _ g (mem_univ i)]
    simp [g,Finset.prod_congr rfl (show ∀ j ∈ univ.erase i, f j = g j from
      fun _ hm => (if_neg (mem_erase.mp hm).1).symm)]
  rw [h,← Equiv.prod_comp (Equiv.swap 0 i),Fin.prod_univ_succ]
  have ne (j : Fin k) : Equiv.swap 0 i j.succ ≠ i := by
    intro he
    exact j.succ_ne_zero ((Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_left _ _).symm))
  simp [mon,omitAt,g,f,ne]

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [IsProbabilityMeasure μ] (u : Uniform μ)

def pair (μ : Measure V) (a b : Fin k → V) := ∫ z, mon a z * star (mon b z) ∂μ

include u in
theorem one (a b : Fin (k+1) → V) :
    (finrank ℂ V + (k : ℂ)) * pair μ a b =
      ∑ i, ⟪a 0,b i⟫_ℂ * pair μ (fun j => a j.succ) (omitAt b i) := by
  let p := fun j : Fin k => a j.succ
  have e := contract u (smooth p) (smooth b) (a 0) (degree p)
  have l (z : V) : ⟪a 0,z⟫_ℂ * mon p z = mon a z := by
    conv_rhs => rw [mon,Fin.prod_univ_succ]
    rfl
  have r (z : V) : mon p z * star (fderiv ℂ (mon b) z (a 0)) =
      ∑ i, ⟪a 0,b i⟫_ℂ * (mon p z * star (mon (omitAt b i) z)) := by
    rw [deriv]
    simp only [erased,Complex.star_def,map_sum,map_mul,inner_conj_symm,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [l,r] at e
  rw [pair,e,integral_finsetSum]
  · simp only [integral_const_mul,pair,p]
  intro i _
  exact (integrable u ((smooth p).continuous.mul (smooth (omitAt b i)).continuous.star)).const_mul _

def normalizer (d k : ℕ) := ∏ j ∈ range k, ((d : ℂ) + j)

include u in
theorem wick (a b : Fin k → V) :
    normalizer (finrank ℂ V) k * pair μ a b =
      ∑ σ : Equiv.Perm (Fin k), ∏ j, ⟪a j,b (σ j)⟫_ℂ := by
  induction k with
  | zero =>
    simp [normalizer,pair,mon]
  | succ k ih =>
    rw [normalizer,prod_range_succ,mul_assoc,one u,Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,← normalizer,ih,Finset.mul_sum]
    exact sum_congr rfl fun σ _ => by rw [Fin.prod_univ_succ]; simp [omitAt]

section Array
open HaarEntropy
variable {M I : Type} [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq I]

def axis (p : M × I) : Space M I :=
  PiLp.single 2 p.2 (EuclideanSpace.single p.1 (1:ℂ))

theorem entry (p : M × I) (z : Space M I) : ⟪axis p,z⟫_ℂ = z p.2 p.1 := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single p.2]
  · simp [axis,EuclideanSpace.inner_single_left]
  · intro j _ hj; simp [axis,hj]
  simp

theorem axes (p q : M × I) : ⟪axis p,axis q⟫_ℂ = if p = q then 1 else 0 := by
  rw [entry]
  by_cases h : p.2 = q.2
  · simp [axis,PiLp.single_apply,h,Prod.ext_iff]
  simp [axis,h,Prod.ext_iff]

omit [DecidableEq M] [DecidableEq I] in
theorem dim : finrank ℂ (Space M I) = Fintype.card M * Fintype.card I := by
  rw [(PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => EuclideanSpace ℂ M)).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

omit [DecidableEq M] [DecidableEq I] in
theorem uniform [Nonempty M] [Nonempty I] : Uniform (haar M I) := by
  refine ⟨on_sphere _ _,fun W => ?_⟩
  let R : Space M I ≃ₗᵢ[ℝ] Space M I := ⟨W.toLinearEquiv.restrictScalars ℝ,W.norm_map⟩
  exact invariant M I R

theorem array_moments [Nonempty M] [Nonempty I] (a b : Fin k → M × I) :
    normalizer (Fintype.card M * Fintype.card I) k *
      (∫ z, ∏ i, z (a i).2 (a i).1 * star (z (b i).2 (b i).1) ∂haar M I) =
      ∑ σ : Equiv.Perm (Fin k), ∏ j, if a j = b (σ j) then (1 : ℂ) else 0 := by
  have h := wick uniform (axis ∘ a) (axis ∘ b)
  simp only [dim,pair,mon,Function.comp_apply,innerSL_apply_apply,entry,star_prod] at h
  simp only [Finset.prod_mul_distrib]
  rw [h]
  simp only [← entry,axes]

end Array

end
end FromAxioms.HaarWick
