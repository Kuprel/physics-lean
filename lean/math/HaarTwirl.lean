import math.WilsonCharacter

/-!
# One Haar link of a Wilson graph

Schur orthogonality with the dimension factors kept explicit. The argument
uses the scalar commutant property in `Wilson.Colour` and normalized Haar
measure. There is no large-rank or continuum limit in this step.
-/
namespace Theory.HaarGraph
noncomputable section
open MeasureTheory Matrix Wilson
open scoped ComplexConjugate
set_option autoImplicit false

variable {G n : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [Fintype n] [DecidableEq n]
  (ν : Measure G) [IsProbabilityMeasure ν]

def avg (F : G → Matrix n n ℂ) := Matrix.of fun i j => ∫ g, F g i j ∂ν

theorem finite {E : Type*} [NormedAddCommGroup E] {f : G → E}
    (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [DecidableEq n] in
theorem avg_left (M : Matrix n n ℂ) {F : G → Matrix n n ℂ} (h : Continuous F) :
    avg ν (fun g => M * F g) = M * avg ν F := by
  ext i j
  simp only [avg,of_apply,Matrix.mul_apply]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  exact fun _ _ => finite ν (by fun_prop)

omit [DecidableEq n] in
theorem avg_right (M : Matrix n n ℂ) {F : G → Matrix n n ℂ} (h : Continuous F) :
    avg ν (fun g => F g * M) = avg ν F * M := by
  ext i j
  simp only [avg,of_apply,Matrix.mul_apply]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  exact fun _ _ => finite ν (by fun_prop)

omit [DecidableEq n] in
theorem avg_trace {F : G → Matrix n n ℂ} (h : Continuous F) :
    (∫ g, (F g).trace ∂ν) = (avg ν F).trace := by
  simp only [avg,trace,diag_apply,of_apply]
  exact integral_finsetSum _ (fun _ _ => finite ν (by fun_prop))

variable [Group G] [IsTopologicalGroup G] [ν.IsMulLeftInvariant] (R : Colour G n)

omit [CompactSpace G] [IsProbabilityMeasure ν] [Fintype n] [DecidableEq n] in
theorem translate (F : G → Matrix n n ℂ) (x : G) :
    avg ν (fun g => F (x*g)) = avg ν F := by
  ext i j
  exact integral_mul_left_eq_self (μ := ν) (fun g => F g i j) x

def rotate (M : Matrix n n ℂ) (g : G) := R.ρ g * M * R.ρ g⁻¹

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem rotate_cont (M : Matrix n n ℂ) :
    Continuous (rotate R M) := by
  have := R.cont
  unfold rotate
  fun_prop

theorem scalar (M : Matrix n n ℂ) :
    ∃ c : ℂ, avg ν (rotate R M) = c • (1 : Matrix n n ℂ) := by
  apply R.irreducible
  intro x
  rw [← avg_left ν _ (rotate_cont R M),← translate ν (rotate R M) x,
    ← avg_right ν _ (F := fun g => rotate R M (x*g)) ((rotate_cont R M).comp (continuous_const.mul continuous_id))]
  apply congrArg (avg ν)
  funext g
  simp only [rotate,map_mul,_root_.mul_inv_rev,mul_assoc]
  rw [← map_mul R.ρ x⁻¹ x,inv_mul_cancel,map_one,mul_one]

variable [Nonempty n]

theorem twirl (M : Matrix n n ℂ) :
    avg ν (rotate R M) = (M.trace / Fintype.card n) • (1 : Matrix n n ℂ) := by
  obtain ⟨c,e⟩ := scalar ν R M
  have h := avg_trace ν (rotate_cont R M)
  have t (g : G) : (rotate R M g).trace = M.trace := by
    rw [rotate,trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  simp only [t,integral_const,probReal_univ,one_smul,e,trace_smul,trace_one,smul_eq_mul] at h
  rw [e,h,mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := n))]

theorem ortho (i j k l : n) :
    (∫ g, R.ρ g i j * conj (R.ρ g k l) ∂ν) =
      if i = k ∧ j = l then 1 / (Fintype.card n : ℂ) else 0 := by
  have e := congrArg (fun A : Matrix n n ℂ => A i k) (twirl ν R (Matrix.single j l 1))
  have a (g : G) : rotate R (Matrix.single j l 1) g i k =
      R.ρ g i j * conj (R.ρ g k l) := by
    rw [rotate,R.unitary,Matrix.mul_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp
    exact fun b _ e => by rw [Matrix.mul_single_apply_of_ne 1 j l i b e (R.ρ g),zero_mul]
  simp only [avg,of_apply,a,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at e
  rw [e]
  by_cases b : i = k <;> by_cases d : j = l
  · simp [b,d]
  · simp [b,d,Matrix.trace_single_eq_of_ne j l _ d]
  · simp [b]
  · simp [b]

end
end Theory.HaarGraph
