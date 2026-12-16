import FromAxioms.FreeKernel

/-!
# Joint laws of finitely many centered Gaussian probes

Use the characteristic function in arbitrary finite dimension, including
degenerate covariance matrices. No inverse or lower bound is needed.
-/
namespace FromAxioms.GaussianVectors
open Filter Topology MeasureTheory ProbabilityTheory Finset
open GaussianVertex (Centered)
noncomputable section
variable {I : Type} [Fintype I]

abbrev Vec (I : Type) := EuclideanSpace ℝ I

def gaussian (A : I → I → ℝ) (t : Vec I) : ℂ :=
  Complex.exp (-(↑(∑ i, ∑ j, t i * (t j * A i j)) : ℂ) / 2)

theorem continuous (A : I → I → ℝ) : Continuous (gaussian A) := by
  unfold gaussian
  fun_prop

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsGaussian μ]

def vector (X : I → StrongDual ℝ D) : D →L[ℝ] Vec I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi X)

omit [Fintype I] [MeasurableSpace D] [BorelSpace D] in
theorem coordinate (X : I → StrongDual ℝ D) (x : D) (i : I) :
    vector X x i = X i x := rfl

def joint (X : I → StrongDual ℝ D) : ProbabilityMeasure (Vec I) :=
  ⟨μ.map (vector X),Measure.isProbabilityMeasure_map (vector X).measurable.aemeasurable⟩

theorem characteristic (h : Centered μ) (X : I → StrongDual ℝ D) (t : Vec I) :
    charFun (joint μ X : Measure (Vec I)) t = gaussian (fun i j => cov[X i,X j; μ]) t := by
  change charFun (μ.map (vector X)) t = _
  rw [charFun_eq_charFunDual_toDualMap,charFunDual_map,IsGaussian.charFunDual_eq,
    integral_complex_ofReal,h,Complex.ofReal_zero,zero_mul,zero_sub,← neg_div]
  let L := (InnerProductSpace.toDualMap ℝ (Vec I) t).comp (vector X)
  have e : ⇑L = fun x => ∑ i, t i * X i x := by
    ext1 x
    unfold L
    rw [ContinuousLinearMap.comp_apply,InnerProductSpace.toDualMap_apply_apply,PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [Real.inner_apply]
    rfl
  have lp (i) := (IsGaussian.memLp_dual μ (X i) 2 (by simp)).const_mul (t i)
  rw [← covariance_self L.measurable.aemeasurable,e,covariance_fun_sum_fun_sum lp lp]
  simp_rw [covariance_const_mul_left,covariance_const_mul_right]
  rfl

end
end FromAxioms.GaussianVectors

namespace FromAxioms.GaussianVectors
open Filter Topology MeasureTheory ProbabilityTheory Finset
open GaussianVertex (Centered)
noncomputable section
variable {I : Type} [Fintype I]

/-- The probe count is fixed, while the underlying spaces and measures
may vary with the cutoff. -/
theorem convergence {u : ℕ → ProbabilityMeasure (Vec I)} {C : ℕ → I → I → ℝ}
    {A : I → I → ℝ}
    (v : ∀ n t, charFun (u n : Measure (Vec I)) t = gaussian (C n) t)
    (c : ∀ i j, Tendsto (fun n => C n i j) atTop (𝓝 (A i j))) :
    ∃ ν : ProbabilityMeasure (Vec I),
      charFun (ν : Measure (Vec I)) = gaussian A ∧ Tendsto u atTop (𝓝 ν) := by
  have h (t : Vec I) :
      Tendsto (fun n => charFun (u n : Measure (Vec I)) t) atTop (𝓝 (gaussian A t)) := by
    simp_rw [v,gaussian]
    have e : Tendsto (fun n => ∑ i, ∑ j, t i * (t j * C n i j)) atTop
        (𝓝 (∑ i, ∑ j, t i * (t j * A i j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((c i j).const_mul (t j)).const_mul (t i)
    exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp e).neg).div_const _).cexp
  have b : IsTightMeasureSet (Set.range (fun n => (u n : Measure (Vec I)))) :=
    isTightMeasureSet_of_tendsto_charFun (continuous A).continuousAt h
  have k : IsCompact (closure (Set.range u)) :=
    isCompact_closure_of_isTightMeasureSet (by simp; exact b)
  obtain ⟨ν,_,φ,hφ,z⟩ := k.tendsto_subseq (x := u) (fun n => subset_closure (Set.mem_range_self n))
  have p : charFun (ν : Measure (Vec I)) = gaussian A := by
    ext1 t
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp z t)
      ((h t).comp hφ.tendsto_atTop)
  exact ⟨ν,p,ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr (by rw [p]; exact h)⟩

open FreeKernel (field pull)
open GreenLimit (Rotation)
open BulkDistribution (Test)
open QuarticLattice (law)
variable {m : ℝ}

def samples (m : ℝ) (f : I → Test) (n : ℕ) := joint (law n m) (fun i => field (f i) n)

theorem exists_limit (hm : 1 ≤ m) (f : I → Test) :
    ∃ ν : ProbabilityMeasure (Vec I),
      charFun (ν : Measure (Vec I)) = gaussian (fun i j => FreeKernel.covariance hm (f i) (f j)) ∧
      Tendsto (samples m f) atTop (𝓝 ν) :=
  convergence (C := fun n i j => cov[field (f i) n,field (f j) n; law n m])
    (fun n => characteristic _ (QuarticLattice.centered n m) (fun i => field (f i) n))
    (fun i j => FreeKernel.limit hm (f i) (f j))

def continuum (hm : 1 ≤ m) (f : I → Test) := (exists_limit hm f).choose

theorem limit (hm : 1 ≤ m) (f : I → Test) :
    Tendsto (samples m f) atTop (𝓝 (continuum hm f)) :=
  (exists_limit hm f).choose_spec.2

theorem invariant (hm : 1 ≤ m) (f : I → Test) (R : Rotation) :
    continuum hm (fun i => pull R (f i)) = continuum hm f := by
  apply Subtype.ext
  change (continuum hm (fun i => pull R (f i)) : Measure (Vec I)) = (continuum hm f : Measure (Vec I))
  apply Measure.ext_of_charFun
  rw [show charFun (continuum hm (fun i => pull R (f i)) : Measure (Vec I)) = _ from
    (exists_limit hm (fun i => pull R (f i))).choose_spec.1,
    show charFun (continuum hm f : Measure (Vec I)) = _ from (exists_limit hm f).choose_spec.1]
  simp_rw [FreeKernel.covariance,FreeKernel.invariant hm R]

theorem rotated (hm : 1 ≤ m) (f : I → Test) (R : Rotation) :
    Tendsto (samples m (fun i => pull R (f i))) atTop (𝓝 (continuum hm f)) :=
  invariant hm f R ▸ limit hm (fun i => pull R (f i))

end
end FromAxioms.GaussianVectors
