import math.HaarTwirl

/-!
# Integrating a pair of fundamental traces and a handle

The orientation factor 1/2 for the real trace uses a central phase of
order greater than two. The handle factor is 1/d² for any irreducible
unitary representation of dimension d.
-/
namespace Theory.HaarGraph
noncomputable section
open MeasureTheory Matrix Wilson
open scoped ComplexConjugate
set_option autoImplicit false

variable {G n : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [Fintype n] [DecidableEq n] [Nonempty n]
  [Group G] [IsTopologicalGroup G] (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] (R : Colour G n)

def loop (g : G) := (R.ρ g).trace

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Nonempty n] [IsTopologicalGroup G] in
theorem loop_cont : Continuous (loop R) := by
  have := R.cont
  unfold loop
  fun_prop

omit [CompactSpace G] [Nonempty n] [IsProbabilityMeasure ν] in
theorem loop_zero : (∫ g, loop R g ∂ν) = 0 := by
  have e := integral_mul_left_eq_self (μ := ν) (loop R) R.z
  simp only [loop,R.twist,trace_smul,smul_eq_mul,integral_const_mul] at e
  have a : R.phase ≠ 1 := fun k => R.charged (by rw [k,Complex.one_re])
  by_contra k
  exact a ((mul_eq_right₀ k).mp e)

omit [Nonempty n] in
theorem mean_zero : (∫ g, R.χ g ∂ν) = 0 := by
  change (∫ g, (loop R g).re / Fintype.card n ∂ν) = 0
  rw [integral_div]
  simp only [← Complex.reCLM_apply,Complex.reCLM.integral_comp_comm (finite ν (loop_cont R)),
    loop_zero,map_zero,zero_div]

omit [CompactSpace G] [Nonempty n] [IsProbabilityMeasure ν] in
theorem no_square (d : R.phase^2 ≠ 1) : (∫ g, loop R g ^ 2 ∂ν) = 0 := by
  have e := integral_mul_left_eq_self (μ := ν) (fun g => loop R g ^ 2) R.z
  simp only [loop,R.twist,trace_smul,smul_eq_mul,mul_pow,integral_const_mul] at e
  by_contra k
  exact d ((mul_eq_right₀ k).mp e)

theorem contraction :
    avg ν (fun g => loop R g • R.ρ g⁻¹) =
      (1 / (Fintype.card n : ℂ)) • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [avg,of_apply,loop,trace,diag_apply,Matrix.smul_apply,smul_eq_mul,
    R.unitary,conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [ortho]
    by_cases e : i = j
    · subst j
      simp
    · simp [e,show ∀ k : n, ¬(k = j ∧ k = i) from fun _ p => e (p.2.symm.trans p.1)]
  intro k _
  have := R.cont
  exact finite ν (by fun_prop)

theorem square_norm : (∫ g, loop R g * conj (loop R g) ∂ν) = 1 := by
  have c : Continuous (fun g => loop R g • R.ρ g⁻¹) := by
    have := R.cont
    exact (loop_cont R).smul (by fun_prop)
  have z := avg_trace ν c
  rw [contraction] at z
  simp only [trace_smul,smul_eq_mul,trace_one,R.unitary,trace_conjTranspose,
    Complex.star_def] at z
  rw [div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := n))] at z
  exact z

theorem coefficient (d : R.phase^2 ≠ 1) : R.coeff ν = 1 / (2*(Fintype.card n : ℝ)^2) := by
  have l := loop_cont R
  have a := finite ν (show Continuous (fun g => loop R g ^ 2) by fun_prop)
  have b := finite ν (show Continuous (fun g => loop R g * conj (loop R g)) by fun_prop)
  have z := Complex.reCLM.integral_comp_comm (a.add b)
  simp only [Pi.add_apply] at z
  rw [integral_add a b,no_square ν R d,square_norm] at z
  simp only [Complex.reCLM_apply,zero_add,Complex.one_re] at z
  rw [← z,← integral_div]
  apply integral_congr_ae
  filter_upwards with g
  change (loop R g).re / Fintype.card n * ((loop R g).re / Fintype.card n) = _
  simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def handle (u v : G) := u * v * u⁻¹ * v⁻¹

theorem one_link (x v : G) :
    (∫ u, loop R (x * handle u v) ∂ν) =
      (loop R v / Fintype.card n) * loop R (x*v⁻¹) := by
  have a := rotate_cont R (R.ρ v)
  have b : Continuous (fun u => rotate R (R.ρ v) u * R.ρ v⁻¹) := a.mul continuous_const
  have e := avg_trace ν (F := fun u => R.ρ x * (rotate R (R.ρ v) u * R.ρ v⁻¹))
    (continuous_const.mul b)
  rw [avg_left ν _ b,avg_right ν _ a,twirl,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,trace_smul,smul_eq_mul] at e
  simpa only [loop,handle,map_mul,rotate] using e

theorem handle_loop (x : G) :
    (∫ v, ∫ u, loop R (x * handle u v) ∂ν ∂ν) =
      loop R x / (Fintype.card n : ℂ)^2 := by
  have c : Continuous (fun g => loop R g • R.ρ g⁻¹) := by
    have := R.cont
    exact (loop_cont R).smul (by fun_prop)
  have e := avg_trace ν (F := fun v => R.ρ x * (loop R v • R.ρ v⁻¹))
    (continuous_const.mul c)
  rw [avg_left ν _ c,contraction,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul] at e
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,← map_mul] at e
  simp only [one_link,div_mul_eq_mul_div,integral_div]
  unfold loop at *
  rw [e]
  ring

theorem handle_character (x : G) :
    (∫ v, ∫ u, R.χ (x * handle u v) ∂ν ∂ν) =
      R.χ x / (Fintype.card n : ℝ)^2 := by
  let f (v u : G) := loop R (x * handle u v)
  have c : Continuous (Function.uncurry f) :=
    (loop_cont R).comp (show Continuous (fun z : G × G => x * handle z.2 z.1) by
      unfold handle
      fun_prop)
  have e (v : G) := finite ν (f := f v)
    (c.comp (continuous_const.prodMk continuous_id))
  have l : Continuous (fun v => ∫ u, f v u ∂ν) := by
    simp only [f,one_link]
    have := loop_cont R
    fun_prop
  change (∫ v, ∫ u, (f v u).re / Fintype.card n ∂ν ∂ν) = _
  simp only [integral_div,← Complex.reCLM_apply,Complex.reCLM.integral_comp_comm (e _),
    Complex.reCLM.integral_comp_comm (finite ν l),f,handle_loop]
  rw [Complex.reCLM_apply]
  simp [Colour.χ,loop,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.div_ofReal_re,div_right_comm]

end
end Theory.HaarGraph
