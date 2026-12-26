import Mathlib
import math.Irreducible

/-!
# An entropy bound from a low-rank approximate ground-state projector

In Schmidt coordinates eᵢ = aᵢ ⊗ bᵢ, the trace test is the sum of the
diagonal amplitudes. It is bounded by one on normalized product states
and by √D times the norm on states of Schmidt rank ≤ D. Applying the
test to the fixed ground state bounds its sum of Schmidt coefficients
without any dependence on the length of the interval.
-/
namespace Theory.SchmidtArea
open Real
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def traceTest (e : ι → H) (x : H) := ⟪∑ i, e i,x⟫_ℂ

/-- The only product-state data used are its diagonal overlaps in
the given Schmidt bases. The two inequalities allow incomplete bases. -/
def Product (e : ι → H) (x : H) := ∃ a b : ι → ℂ,
  (∑ i, ‖a i‖^2) ≤ 1 ∧ (∑ i, ‖b i‖^2) ≤ 1 ∧ ∀ i, ⟪e i,x⟫_ℂ = a i*b i

def Rank (e : ι → H) (D : ℕ) (x : H) := ∃ k ≤ D, ∃ (v : Fin k → H) (c : Fin k → ℂ),
  Orthonormal ℂ v ∧ (∀ i, Product e (v i)) ∧ x = ∑ i, c i • v i

theorem test_product {e : ι → H} {x : H} (h : Product e x) :
    ‖traceTest e x‖ ≤ 1 := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  simp only [traceTest,sum_inner,he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  have h' := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)).trans
    (mul_le_mul ha hb (by positivity) zero_le_one)
  nlinarith

theorem pythagoras {v : ι → H} (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i, c i • v i‖^2 = ∑ i, ‖c i‖^2 := by
  have h := hv.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h
  simp_rw [mul_comm (conj (c _)),Complex.mul_conj,← Complex.sq_norm] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow]
  exact h

theorem test_rank {e : ι → H} {D : ℕ} {x : H} (h : Rank e D x) :
    ‖traceTest e x‖ ≤ √(D:ℝ) * ‖x‖ := by
  obtain ⟨k,hk,v,c,hv,hp,rfl⟩ := h
  rw [traceTest,inner_sum]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ i, ‖c i‖) ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [inner_smul_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (test_product (hp i))
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℝ)) (fun i => ‖c i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at e
  have h2 := e.trans (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ D by exact_mod_cast hk)
    (by positivity))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity),pythagoras hv]
  exact h2

def ket (e : ι → H) (r : ι → ℝ) := ∑ i, (r i : ℂ) • e i
def entropy (r : ι → ℝ) := ∑ i, -(r i)^2 * log ((r i)^2)

theorem ent_bound {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hn : ∑ i, (r i)^2 = 1)
    {S : ℝ} (hs : 0 < S) (hb : (∑ i, r i) ≤ S) : entropy r ≤ 2*log S := by
  have h (i : ι) : -(r i)^2 * log ((r i)^2) ≤
      (r i)^2 * (2*log S - 2) + r i * (2/S) := by
    rcases (hr i).eq_or_lt with he|hp
    · simp [← he]
    have e := log_le_sub_one_of_pos (by positivity : 0 < (r i*S)⁻¹)
    rw [log_inv, log_mul hp.ne' hs.ne'] at e
    rw [log_pow]
    push_cast
    have g := mul_le_mul_of_nonneg_left e (sq_nonneg (r i))
    have ht : (r i)^2 * (r i*S)⁻¹ = r i / S := by field_simp
    rw [mul_sub,ht] at g
    simp only [div_eq_mul_inv] at *
    linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,← Finset.sum_mul,hn]
  have h' := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2/S)
  rw [mul_div_cancel₀ _ hs.ne'] at h'
  linarith
end
end Theory.SchmidtArea
