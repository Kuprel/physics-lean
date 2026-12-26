import math.PureSpectralTests

/-!
# Dephasing by arbitrary pure records

The environment can have any finite dimension. No orthogonality of its two
records is assumed. The distance is computed from the eigenvalues of their
difference using its cubic relation, including coincident records.
-/
noncomputable section
namespace Theory.Dephasing
open Matrix Composite Universal TraceDistance SpectralTests
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Hermitian difference whose nonzero eigenvalues have common modulus,
the squared trace fixes their total absolute mass. -/
theorem cubic {A : Matrix n n ℂ} (h : A.IsHermitian) {d : ℝ}
    (hc : A * A * A = d • A) (ht : (A * A).trace.re = 2*d) :
    (∑ i, |h.eigenvalues i|) / 2 = Real.sqrt d := by
  have hs : A * A = spec h (fun x => x*x) := by
    have e := spec_mul h (fun x => x) (fun x => x)
    rwa [spec_id] at e
  have he : ∀ i, h.eigenvalues i * h.eigenvalues i * h.eigenvalues i = d * h.eigenvalues i := by
    apply (spec_eq h (fun x => x*x*x) (fun x => d*x)).mp
    rw [← spec_mul h (fun x => x*x) (fun x => x),← spec_smul h d (fun x => x),
      spec_id,← hs,hc]
  rw [hs,spec_trace] at ht
  have hd : 0 ≤ d := by
    have hx := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_self_nonneg (h.eigenvalues i))
    linarith only [hx,ht]
  have hsq := Real.sq_sqrt hd
  have a (i : n) : Real.sqrt d * |h.eigenvalues i| = h.eigenvalues i * h.eigenvalues i := by
    by_cases hz : h.eigenvalues i = 0
    · simp [hz]
    have hx := mul_right_cancel₀ hz (he i)
    have b : |h.eigenvalues i| = Real.sqrt d :=
      (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs,sq,hx,hsq])
    rw [b,← sq,hsq,hx]
  rcases hd.eq_or_lt with hz | hp
  · have zero (i : n) : h.eigenvalues i = 0 := by
      have b := a i
      rw [← hz,Real.sqrt_zero,zero_mul] at b
      exact mul_self_eq_zero.mp b.symm
    simp [zero,← hz]
  apply mul_left_cancel₀ (Real.sqrt_pos.2 hp).ne'
  rw [← mul_div_assoc,Finset.mul_sum]
  simp_rw [a]
  rw [ht,← sq,hsq]; ring

variable {u v : n → ℂ}

omit [DecidableEq n] in
theorem overlap_product (u v : n → ℂ) :
    (star u ⬝ᵥ v) * (star v ⬝ᵥ u) = (‖star u ⬝ᵥ v‖ ^ 2 : ℝ) := by
  rw [Matrix.star_dotProduct v u,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem record_distance (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    distance (ketbra_posSemidef u) (ketbra_posSemidef v) =
      Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2) := by
  let P := ketbra u u
  let Q := ketbra v v
  let r := ‖star u ⬝ᵥ v‖^2
  have hP : P * P = P := by simp [P,ketbra_mul_ketbra,hu]
  have hQ : Q * Q = Q := by simp [Q,ketbra_mul_ketbra,hv]
  have e : (star v ⬝ᵥ u) * (star u ⬝ᵥ v) = (r:ℂ) :=
    (mul_comm _ _).trans (overlap_product u v)
  have a : P * Q * P = r • P := by
    rw [show P = _ from rfl,show Q = _ from rfl,ketbra_mul_ketbra,Matrix.smul_mul,
      ketbra_mul_ketbra,smul_smul,overlap_product]
    rfl
  have b : Q * P * Q = r • Q := by
    unfold Q P
    rw [ketbra_mul_ketbra,Matrix.smul_mul,ketbra_mul_ketbra,smul_smul,e]
    rfl
  have trP : P.trace = 1 := (ketbra_trace _ _).trans hu
  have trQ : Q.trace = 1 := (ketbra_trace _ _).trans hv
  have tr : (P * Q).trace = (r:ℂ) := by
    unfold P Q
    rw [ketbra_mul_ketbra,trace_smul,ketbra_trace,smul_eq_mul,overlap_product]
  apply cubic ((ketbra_posSemidef u).isHermitian.sub (ketbra_posSemidef v).isHermitian)
  · change (P - Q) * (P - Q) * (P - Q) = (1 - r) • (P - Q)
    have pp : Q * P * P = Q * P := by rw [Matrix.mul_assoc,hP]
    have qq : P * Q * Q = P * Q := by rw [Matrix.mul_assoc,hQ]
    simp only [sub_mul,mul_sub,pp,qq,hP,hQ,a,b,sub_smul,one_smul,smul_sub]
    abel
  · change ((P - Q) * (P - Q)).trace.re = 2*(1-r)
    rw [sub_mul,mul_sub,mul_sub,hP,hQ,trace_sub,trace_sub,trace_sub,
      trace_mul_comm Q,tr,trP,trQ]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re]
    ring

/-- The controlled recording isometry sends |i⟩ to |i⟩ ⊗ |record i⟩. -/
def writer (r : Fin 2 → n → ℂ) : Matrix (Fin 2 × n) (Fin 2) ℂ :=
  Matrix.of fun a i => if a.1 = i then r i a.2 else 0

theorem isometry (r : Fin 2 → n → ℂ) (hr : ∀ i, star (r i) ⬝ᵥ r i = 1) :
    (writer r)ᴴ * writer r = 1 := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases he : i = j
  · subst j
    simpa [writer,Matrix.one_apply,dotProduct] using hr i
  · simp [writer,Matrix.one_apply,he,Ne.symm he,mul_ite]

theorem reduced (r : Fin 2 → n → ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ptraceB (writer r * ρ * (writer r)ᴴ) i j = ρ i j * (star (r j) ⬝ᵥ r i) := by
  simp only [ptraceB_apply,Matrix.mul_apply,writer,Matrix.of_apply,
    conjTranspose_apply,dotProduct,Pi.star_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  fin_cases j <;> simp [ite_mul] <;> ring

theorem tradeoff (r : Fin 2 → n → ℂ) (hr : ∀ i, star (r i) ⬝ᵥ r i = 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) {γ t : ℝ}
    (h : ‖star (r 1) ⬝ᵥ r 0‖ = Real.exp (-γ*t)) :
    let σ := ptraceB (writer r * ρ * (writer r)ᴴ)
    (∀ i, σ i i = ρ i i) ∧ ‖σ 0 1‖ = ‖ρ 0 1‖ * Real.exp (-γ*t) ∧
    distance (ketbra_posSemidef (r 1)) (ketbra_posSemidef (r 0)) =
      Real.sqrt (1 - Real.exp (-2*γ*t)) := by
  dsimp only
  refine ⟨fun i => by rw [reduced,hr,mul_one],by rw [reduced,norm_mul,h],?_⟩
  rw [record_distance (hr 1) (hr 0),h,sq,← Real.exp_add,show -γ*t + -γ*t = -2*γ*t by ring]

end Theory.Dephasing
