import FromAxioms.Thermal

/-!
# Finite-system linear response and the equilibrium spectrum

In the interaction picture, with ℏ = k_B = 1, the perturbation is −g B(s).
The observable A is already evolved to the observation time. We derive the
derivative in the drive strength g from the evolution in time. The frequency
convention is exp(−iωt), with no Fourier normalization on a spectral line.
-/
namespace FromAxioms.LinearResponse
open Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Op" => Matrix I I ℂ

/-- Uniform first-order control in time. We only use unitarity and the
Schrödinger equation, with no differentiability in the coupling assumed. -/
theorem variation {K : ℝ → Op} {U : ℝ → ℝ → Op} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn K (Icc 0 t))
    (init : ∀ g, U g 0 = 1)
    (unit : ∀ g s, s ∈ Icc 0 t → U g s ∈ unitary Op)
    (eqn : ∀ g s, s ∈ Icc 0 t → HasDerivAt (U g) (g • (K s * U g s)) s) :
    U 0 t = 1 ∧ HasDerivAt (fun g => U g t) (∫ s in (0:ℝ)..t, K s) 0 := by
  obtain ⟨M,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM : 0 ≤ M := (norm_nonneg _).trans (bd 0 (left_mem_Icc.mpr ht))
  have change (g s : ℝ) (hs : s ∈ Icc 0 t) : ‖U g s - 1‖ ≤ |g| * M * t := by
    have lim (x) (hx : x ∈ Ico 0 t) : ‖g • (K x * U g x)‖ ≤ |g| * M := by
      have mem := Ico_subset_Icc_self hx
      have e : ‖K x * U g x‖ = ‖K x‖ :=
        CStarRing.norm_mul_coe_unitary _ ⟨_,unit g x mem⟩
      rw [norm_smul,Real.norm_eq_abs,e]
      exact mul_le_mul_of_nonneg_left (bd _ mem) (abs_nonneg _)
    have b := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (eqn g x hx).hasDerivWithinAt) lim s hs
    rw [init,sub_zero] at b
    exact b.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have zero : U 0 t = 1 := by
    have e := change 0 t (right_mem_Icc.mpr ht)
    simpa [sub_eq_zero] using e
  refine ⟨zero,hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  simp only [zero_add,zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun g : ℝ => M * (|g| * M * t) * t) (𝓝[≠] 0) (𝓝 0) := by
    have lim : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((lim.abs.mul_const M).mul_const t).const_mul M).mul_const t
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : g ≠ 0 := hg
  have cu : ContinuousOn (U g) (Icc 0 t) :=
    fun x hx => (eqn g x hx).continuousAt.continuousWithinAt
  have it : IntervalIntegrable (fun s => K s * U g s) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hc.mul cu)
  have du := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := U g) (f' := fun x => g • (K x * U g x))
    (by rw [uIcc_of_le ht]; exact eqn g) (it.smul g)
  rw [intervalIntegral.integral_smul, init] at du
  have ik : IntervalIntegrable K MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hc)
  rw [← du, inv_smul_smul₀ hg0, ← intervalIntegral.integral_sub it ik]
  have bound (x) (hx : x ∈ uIoc 0 t) :
      ‖K x * U g x - K x‖ ≤ M * (|g| * M * t) := by
    rw [uIoc_of_le ht] at hx
    have mem := Ioc_subset_Icc_self hx
    rw [← show K x * (U g x - 1) = K x * U g x - K x by rw [mul_sub,mul_one]]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (bd _ mem) (change _ _ mem) (norm_nonneg _) hM)
  simpa [abs_of_nonneg ht] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => K x * U g x - K x) bound

/-- Kubo formula for an arbitrary finite initial state, in particular for
the equilibrium density at any temperature. The integral is retarded. -/
theorem kubo (ρ A : Op) {B : ℝ → Op} {U : ℝ → ℝ → Op} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn B (Icc 0 t))
    (init : ∀ g, U g 0 = 1)
    (unit : ∀ g s, s ∈ Icc 0 t → U g s ∈ unitary Op)
    (eqn : ∀ g s, s ∈ Icc 0 t →
      HasDerivAt (U g) (g • ((Complex.I • B s) * U g s)) s) :
    HasDerivAt (fun g => (ρ * ((U g t)ᴴ * A * U g t)).trace)
      (∫ s in (0:ℝ)..t, Complex.I * (ρ * (A * B s - B s * A)).trace) 0 := by
  have ⟨z,d⟩ := variation (K := fun s => Complex.I • B s)
    ht ((continuousOn_const (c := Complex.I)).smul hc) init unit eqn
  let L := (traceLinearMap I ℝ ℂ).toContinuousLinearMap
  let M := ContinuousLinearMap.mul ℝ Op
  let C := (L.comp (M ρ)).comp (M A - M.flip A)
  let K := ∫ s in (0:ℝ)..t, Complex.I • B s
  have skew : star K = -K := by
    have const : HasDerivAt (fun g => star (U g t) * U g t) (0 : Op) 0 := by
      rw [show (fun g => star (U g t) * U g t) = fun _ => (1 : Op)
        from funext fun g => (unit g t (right_mem_Icc.mpr ht)).1]
      exact hasDerivAt_const _ _
    have e := (d.star.mul d).unique const
    rw [z,star_one,mul_one,one_mul] at e
    exact eq_neg_of_add_eq_zero_left e
  have dc : HasDerivAt (fun g => (ρ * ((U g t)ᴴ * A * U g t)).trace) (C K) 0 := by
    refine (L.hasFDerivAt.comp_hasDerivAt 0 (((d.star.mul_const A).mul d).const_mul ρ)).congr_deriv ?_
    change L (ρ * (star K * A * U 0 t + star (U 0 t) * A * K)) =
      L (ρ * (A * K - K * A))
    rw [skew,z,star_one,one_mul,mul_one,neg_mul,neg_add_eq_sub]
  refine dc.congr_deriv ?_
  have ik : IntervalIntegrable (fun s => Complex.I • B s) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact (continuousOn_const (c := Complex.I)).smul hc)
  unfold K
  rw [← C.intervalIntegral_comp_comm ik]
  apply intervalIntegral.integral_congr
  intro s _
  change (ρ * (A * (Complex.I • B s) - (Complex.I • B s) * A)).trace = _
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,mul_smul_comm,trace_smul,smul_eq_mul]

open Thermal
/-- Keep all matrix elements with the selected Bohr frequency, including
all degeneracies. -/
def line (E : I → ℝ) (A : Op) (ω : ℝ) : Op :=
  Matrix.of (fun i j => if E j - E i = ω then A i j else 0)

def gaps (E : I → ℝ) := Finset.univ.image fun p : I × I => E p.2 - E p.1

omit [DecidableEq I] in
theorem spectrum (E : I → ℝ) (A : Op) :
    ∑ ω ∈ gaps E, line E A ω = A := by
  ext i j
  have h : E j - E i ∈ gaps E :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  simp [Matrix.sum_apply,line,h]

omit [Fintype I] [DecidableEq I] in
theorem evolution (E : I → ℝ) (A : Op) (ω : ℝ) (z : ℂ) :
    evolve E 1 z (line E A ω) =
      Complex.exp (-(ω : ℂ) * z * Complex.I) • line E A ω := by
  ext i j
  by_cases h : E j - E i = ω
  · have e : (E i : ℂ) - E j = -ω := by rw [← h,Complex.ofReal_sub,neg_sub]
    simp [evolve,line,h,e]
  simp [evolve,line,h]

/-- The KMS boundary identity on a single frequency fixes the ratio of
the two orderings even if the line contains many transitions. -/
theorem detailed_balance (E : I → ℝ) (A B ρ : Op) (T ω : ℝ)
    (kms : ∀ X : Op, (ρ * evolve E 1 (-((1 / T : ℝ) : ℂ) * Complex.I) X * B).trace =
      (ρ * B * X).trace) :
    (ρ * B * line E A ω).trace =
      (Real.exp (-ω/T) : ℂ) * (ρ * line E A ω * B).trace := by
  rw [← kms,evolution,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,
    Complex.ofReal_exp]
  congr 2
  push_cast
  rw [mul_assoc _ _ Complex.I,mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
  ring

/-- Fluctuation–dissipation in spectral form. The commutator line in
the response equals tanh(ω/(2T)) times the symmetrized line, with the
same normalization on both sides. This includes zero frequency. -/
theorem fluctuation_dissipation (E : I → ℝ) (A B ρ : Op) (T ω : ℝ)
    (kms : ∀ X : Op, (ρ * evolve E 1 (-((1 / T : ℝ) : ℂ) * Complex.I) X * B).trace =
      (ρ * B * X).trace) :
    (ρ * (line E A ω * B - B * line E A ω)).trace =
      (Real.tanh (ω / (2*T)) : ℂ) * (ρ * (line E A ω * B + B * line E A ω)).trace := by
  let x := ω / (2*T)
  have e : -ω/T = -x - x := by unfold x; ring
  have pos : 0 < Real.exp x + Real.exp (-x) := by positivity
  have ratio : (1:ℝ) - Real.exp (-ω/T) = Real.tanh x * (1 + Real.exp (-ω/T)) := by
    rw [Real.tanh_eq,e,Real.exp_sub]
    field_simp
  have r := congrArg Complex.ofReal ratio
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_mul] at r
  rw [Matrix.mul_sub,Matrix.mul_add,trace_sub,trace_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    detailed_balance E A B ρ T ω kms]
  change _ = (Real.tanh x : ℂ) * _
  linear_combination (ρ * line E A ω * B).trace * r

variable [Nonempty I] in
theorem thermal_spectrum (E : I → ℝ) (A B : Op) {T : ℝ} (h : 0 < T) (ω : ℝ) :
    let ρ := density E 1 T
    (ρ * (line E A ω * B - B * line E A ω)).trace =
      (Real.tanh (ω / (2*T)) : ℂ) * (ρ * (line E A ω * B + B * line E A ω)).trace := by
  apply fluctuation_dissipation
  intro X
  have e := (kms_boundary E one_pos h one_pos 0 X B).2.2
  have z : evolve E 1 0 X = X := by ext i j; simp [evolve]
  simpa only [one_mul,zero_sub,neg_mul,z] using e

end
end FromAxioms.LinearResponse
