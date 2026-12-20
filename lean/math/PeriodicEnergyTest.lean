import math.EnergyMultiplicities

/-!
# Detecting an unmatched energy in one period

For a periodic time group, the modulated orbit has its average in
the selected eigenspace. If the initial vector misses that eigenspace,
its real overlap passes through zero within one period.
-/
namespace Theory.EnergyMultiplicities
noncomputable section
set_option autoImplicit false
open QuantumField Submodule MeasureTheory Real
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Stone.Flow E}

theorem turn_phase (p : ℕ) : phase (2*π*p) = 1 := by
  unfold phase
  push_cast
  rw [mul_comm _ (p:ℂ),mul_assoc,Complex.exp_nat_mul_two_pi_mul_I]

theorem full_turn {ι : Type*} [CompleteSpace E] {v : ι → E} {q : ι → ℕ}
    (total : CyclicIsometry.Total v) (hv : ∀ i, v i ∈ level F (q i)) (x : E) :
    F.U (2*π) x = x := by
  refine CyclicIsometry.determine total (A := (F.U (2*π)).toLinearIsometry)
    (B := LinearIsometry.id) (fun i => ?_) x
  change F.U (2*π) (v i) = v i
  rw [hv i,neg_mul,show phase (-(2*π*q i)) = 1 by
    rw [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,← phase,turn_phase,inv_one],one_smul]

def modulate (F : Stone.Flow E) (p : ℕ) (x : E) (t : ℝ) := phase (t*p) • F.U t x

theorem mod_cont (p : ℕ) (x : E) : Continuous (modulate F p x) := by
  exact (show Continuous (fun t : ℝ => phase (t*p)) by unfold phase; fun_prop).smul (F.strong x)

theorem mod_periodic (h : ∀ x, F.U (2*π) x = x) (p : ℕ) (x : E) :
    Function.Periodic (modulate F p x) (2*π) := by
  intro t
  rw [modulate,modulate,add_mul,phase_add,turn_phase,F.add,h,mul_one]

theorem shifted_orbit (p : ℕ) (x : E) (s t : ℝ) :
    F.U s (modulate F p x t) = phase (-s*p) • modulate F p x (s+t) := by
  rw [modulate,modulate,F.add,map_smul,smul_smul,← phase_add,add_mul,neg_mul,neg_add_cancel_left]

variable [CompleteSpace E]

theorem average_mem (h : ∀ x, F.U (2*π) x = x) (p : ℕ) (x : E) :
    (∫ t in (0:ℝ)..2*π, modulate F p x t) ∈ level F p := by
  intro s
  let A := (F.U s).toContinuousLinearEquiv.toContinuousLinearMap
  change A (∫ t in (0:ℝ)..2*π, modulate F p x t) = _
  rw [← A.intervalIntegral_comp_comm ((mod_cont p x).intervalIntegrable _ _)]
  change (∫ t in (0:ℝ)..2*π, F.U s (modulate F p x t)) = _
  simp_rw [shifted_orbit]
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_add_left (modulate F p x),
    add_zero,(mod_periodic h p x).intervalIntegral_add_eq s 0,zero_add]

attribute [local instance] InnerProductSpace.complexToReal

theorem zero_overlap (h : ∀ x, F.U (2*π) x = x) (p : ℕ) {x : E}
    (hx : x ∈ (level F p)ᗮ) :
    ∃ t ∈ Set.Icc (0:ℝ) (2*π), ⟪x,modulate F p x t⟫_ℝ = 0 := by
  let L := innerSL ℝ x
  have z : (∫ t in (0:ℝ)..2*π, L (modulate F p x t)) = 0 := by
    rw [L.intervalIntegral_comp_comm ((mod_cont (F := F) p x).intervalIntegrable _ _)]
    change ⟪x,_⟫_ℝ = 0
    rw [real_inner_eq_re_inner ℂ,inner_left_of_mem_orthogonal (average_mem h p x) hx]
    rfl
  obtain ⟨t,ht,e⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (μ := volume) (a := 0) (b := 2*π)
    (L.continuous.comp (mod_cont (F := F) p x)).continuousOn
    (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => zero_le_one)
  rw [Set.uIcc_of_le (by positivity)] at ht
  refine ⟨t,ht,?_⟩
  simp only [Function.comp_apply,mul_one,z,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (by positivity)

theorem separation (h : ∀ x, F.U (2*π) x = x) (p : ℕ) {x : E}
    (hx : x ∈ (level F p)ᗮ) (unit : ‖x‖ = 1) :
    ∃ t ∈ Set.Icc (0:ℝ) (2*π), ‖phase (-t*p) • x - F.U t x‖ ^ 2 = 2 := by
  obtain ⟨t,ht,z⟩ := zero_overlap h p hx
  refine ⟨t,ht,?_⟩
  have w : phase (t*p) • (phase (-t*p) • x - F.U t x) = x - modulate F p x t := by
    rw [smul_sub,smul_smul,← phase_add,neg_mul,add_neg_cancel,
      show phase 0 = 1 by simp [phase],one_smul,modulate]
  have e := congrArg norm w
  rw [norm_smul,norm_phase,one_mul] at e
  rw [e,norm_sub_sq_real,z,unit,modulate,norm_smul,norm_phase,
    LinearIsometryEquiv.norm_map,unit]
  norm_num

end
end Theory.EnergyMultiplicities
