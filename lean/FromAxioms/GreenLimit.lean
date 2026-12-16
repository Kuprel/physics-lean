import FromAxioms.GreenWaves

/-!
# The free Green kernel as a probability measure

Multiply each lattice row by its physical cell area and by m².
The origin row is then a probability measure on the Euclidean plane.
-/
namespace FromAxioms.GreenLimit
open Filter Topology MeasureTheory Real Finset QuarticLattice MassiveGreen
open GreenWaves (wave angle lengthSq transform)
open BulkDistribution (point)
noncomputable section
variable {n : ℕ} {m : ℝ}

abbrev E := WithLp 2 (ℝ × ℝ)
abbrev Rotation := E ≃ₗᵢ[ℝ] E

def location (i : Site n) : E := WithLp.toLp 2 (point i)

def weight (m : ℝ) (i : Site n) := (m*spacing n)^2 * green m 0 i

theorem pos (p : 0 < m) (i : Site n) : 0 ≤ weight m i :=
  mul_nonneg (sq_nonneg _) (nonneg p 0 i)

theorem total (p : 0 < m) (n : ℕ) : ∑ i : Site n, weight m i = 1 := by
  simp only [weight,← mul_sum,MassiveGreen.mass p]

def row (p : 0 < m) (n : ℕ) : ProbabilityMeasure E :=
  ⟨∑ i : Site n, ENNReal.ofReal (weight m i) • Measure.dirac (location i),by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => pos p i),total p,ENNReal.ofReal_one]⟩

theorem integrate (p : 0 < m) (n : ℕ) {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (f : E → B) :
    (∫ x, f x ∂(row p n : Measure E)) = ∑ i : Site n, weight m i • f (location i) := by
  change (∫ x, f x ∂(∑ i : Site n, ENNReal.ofReal (weight m i) •
    Measure.dirac (location i))) = _
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (pos p i)]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem pairing (i : Site n) (p : E) :
    inner ℝ (location i) p = angle p.ofLp (point i) := by
  rw [WithLp.prod_inner_apply,Real.inner_apply,Real.inner_apply]
  rfl

theorem length (p : E) : lengthSq p.ofLp = ‖p‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,norm_eq_abs,norm_eq_abs,sq_abs,sq_abs]
  rfl

theorem fourier (h : 0 < m) (n : ℕ) (p : E) :
    charFun (row h n : Measure E) p =
      (m:ℂ)^2 * ((transform m cos p.ofLp n:ℂ) + transform m sin p.ofLp n * Complex.I) := by
  rw [charFun_apply,integrate h n]
  simp only [pairing,Complex.exp_ofReal_mul_I,Complex.real_smul,transform,
    Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold wave weight
  push_cast
  ring

def limitChar (m : ℝ) (p : E) : ℂ := (↑(m^2 / (m^2 + ‖p‖^2) : ℝ))

theorem cont (h : 0 < m) : Continuous (limitChar m) := by
  unfold limitChar
  fun_prop (disch := intro x; positivity)

theorem frequency (hm : 1 ≤ m) (p : E) :
    Tendsto (fun n => charFun (row (zero_lt_one.trans_le hm) n : Measure E) p)
      atTop (𝓝 (limitChar m p)) := by
  have c := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (GreenWaves.limit hm GreenWaves.cosine p.ofLp)
  have s := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (GreenWaves.limit hm GreenWaves.sine p.ofLp)
  have a := (c.add (s.mul_const Complex.I)).const_mul ((m:ℂ)^2)
  simp only [cos_zero,sin_zero,length,zero_div,Complex.ofReal_zero,zero_mul,add_zero,
    Function.comp_def,one_div,Complex.ofReal_inv] at a
  simp_rw [fourier]
  unfold limitChar
  rw [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  exact a

end
end FromAxioms.GreenLimit

/-!
# A unique, rotation-invariant free kernel in the continuum

Tightness gives a subsequential probability measure. The computed
characteristic function identifies it uniquely, yields convergence
of the whole sequence and makes every orthogonal symmetry explicit.
-/
namespace FromAxioms.GreenLimit
open Filter Topology MeasureTheory Real Finset QuarticLattice MassiveGreen
open GreenWaves (wave angle lengthSq transform)
open BulkDistribution (point)
noncomputable section
variable {n : ℕ} {m : ℝ}
open scoped BoundedContinuousFunction

theorem existence (hm : 1 ≤ m) :
    ∃ μ : ProbabilityMeasure E, charFun (μ : Measure E) = limitChar m := by
  let p := zero_lt_one.trans_le hm
  let u : ℕ → ProbabilityMeasure E := row p
  have b : IsTightMeasureSet (Set.range (fun n => (u n : Measure E))) :=
    isTightMeasureSet_of_tendsto_charFun (cont p).continuousAt (frequency hm)
  have c : IsCompact (closure (Set.range u)) :=
    isCompact_closure_of_isTightMeasureSet (by simp; exact b)
  obtain ⟨μ,_,φ,hφ,z⟩ := c.tendsto_subseq (x := u) (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨μ,?_⟩
  ext1 x
  exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp z x)
    ((frequency hm x).comp hφ.tendsto_atTop)

def kernel (hm : 1 ≤ m) := (existence hm).choose

theorem characteristic (hm : 1 ≤ m) : charFun (kernel hm : Measure E) = limitChar m :=
  (existence hm).choose_spec

theorem converges (hm : 1 ≤ m) :
    Tendsto (row (zero_lt_one.trans_le hm)) atTop (𝓝 (kernel hm)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun,characteristic hm]
  exact frequency hm

theorem invariant (hm : 1 ≤ m) (R : Rotation) :
    (kernel hm : Measure E).map R = (kernel hm : Measure E) := by
  apply Measure.ext_of_charFun
  ext1 p
  have e : charFun ((kernel hm : Measure E).map R) p =
      charFun (kernel hm : Measure E) (R.symm p) := by
    rw [charFun_apply,integral_map R.continuous.measurable.aemeasurable (by fun_prop),
      charFun_apply]
    simp_rw [R.inner_map_eq_flip]
  rw [e,characteristic hm,limitChar,limitChar,R.symm.norm_map]

theorem test (hm : 1 ≤ m) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∑ i : Site n, weight m i * f (location i)) atTop
      (𝓝 (∫ x, f x ∂(kernel hm : Measure E))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (converges hm) f
  simp_rw [integrate,smul_eq_mul] at h
  exact h

theorem rotated (hm : 1 ≤ m) (R : Rotation) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∑ i : Site n, weight m i * f (R (location i))) atTop
      (𝓝 (∫ x, f x ∂(kernel hm : Measure E))) := by
  let g := f.compContinuous (ContinuousMap.mk R R.continuous)
  have e : (∫ x, g x ∂(kernel hm : Measure E)) = ∫ x, f x ∂(kernel hm : Measure E) := by
    have u := integral_map (μ := (kernel hm : Measure E)) R.continuous.measurable.aemeasurable
      (f := fun x => f x) f.continuous.aestronglyMeasurable
    rw [invariant hm R] at u
    exact u.symm
  rw [← e]
  exact test hm g

end
end FromAxioms.GreenLimit
