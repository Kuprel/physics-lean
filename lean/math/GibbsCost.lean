import math.WilsonWalls

/-!
# An energy bound from a product neighborhood

Under a normalized Gibbs tilt, β times the mean energy is at most
minus the logarithm of the normalized partition function. Restricting
every variable to a common neighborhood of mass p costs exactly
minus log p per variable. The argument is uniform in their number.
-/
namespace Theory.GibbsCost
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Real WilsonResampling

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure (I → G)) [IsProbabilityMeasure μ] (D E : C(I → G,ℝ))
  {β B : ℝ} (weight : ∀ x, D x = exp (-β * E x))

theorem tangent {z : ℝ} (p : 0 < z) (u : ℝ) :
    u*exp (-u) + (log z + 1)*exp (-u) ≤ z := by
  have s := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (log z + u)) (exp_pos (-u)).le
  rw [← exp_add,add_neg_cancel_right,exp_log p] at s
  linarith

include weight in
theorem entropy :
    β*(∫ x, E x ∂tilt μ D) ≤ -log (∫ x, D x ∂μ) := by
  let Z := ∫ x, D x ∂μ
  have hd (x) : 0 < D x := (weight x).symm ▸ exp_pos _
  have p : 0 < Z := partition_pos μ D hd
  have s := integral_mono (μ := μ) (((int_cont μ (D*E)).const_mul β).add
    ((int_cont μ D).const_mul (log Z + 1))) (integrable_const Z)
    (show (fun x => β*((D*E) x)) + (fun x => (log Z+1)*D x) ≤ fun _ => Z from by
      intro x
      simp only [Pi.add_apply,ContinuousMap.mul_apply,weight,neg_mul]
      linarith only [tangent p (β*E x)])
  rw [integral_add' ((int_cont μ (D*E)).const_mul β)
    ((int_cont μ D).const_mul (log Z+1)),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at s
  rw [integral_tilt μ D hd]
  change β*((∫ x, (D*E) x ∂μ)/Z) ≤ -log Z
  rw [← mul_div_assoc,div_le_iff₀ p]
  change β*(∫ x, (D*E) x ∂μ) + (log Z+1)*Z ≤ Z at s
  linarith only [s]

variable (ν : Measure G) [IsProbabilityMeasure ν]

include weight in
theorem product_bound {S : Set G} (m : MeasurableSet S) (r : 0 < ν.real S)
    (q : 0 ≤ β) (u : ∀ x : I → G, (∀ i, x i ∈ S) → E x ≤ B) :
    β*(∫ x, E x ∂tilt (Measure.pi fun _ => ν) D) ≤
      β*B - Fintype.card I * log (ν.real S) := by
  let A := Set.pi (univ : Set I) (fun _ => S)
  let P : Measure (I → G) := Measure.pi fun _ => ν
  have a : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun _ _ => m)
  have d : P.real A = ν.real S ^ Fintype.card I := by
    simp only [P,A,measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
      ENNReal.toReal_pow]
  have hd (x) : 0 < D x := (weight x).symm ▸ exp_pos _
  have k : ν.real S ^ Fintype.card I * exp (-β*B) ≤ ∫ x, D x ∂P := by
    calc
      _ = ∫ _ in A, exp (-β*B) ∂P := by rw [setIntegral_const,d,smul_eq_mul]
      _ ≤ ∫ x in A, D x ∂P := by
        apply setIntegral_mono_on (integrable_const _) (int_cont P D).integrableOn a
        intro x h
        rw [weight]
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (u x (fun i => h i trivial)) (neg_nonpos.mpr q))
      _ ≤ _ := setIntegral_le_integral (int_cont P D) (Filter.Eventually.of_forall fun x => (hd x).le)
  have z := log_le_log (by positivity) k
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp] at z
  exact (entropy P D E weight).trans (by linarith only [z])

end
end Theory.GibbsCost
