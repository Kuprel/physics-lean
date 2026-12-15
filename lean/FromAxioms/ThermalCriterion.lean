import FromAxioms.Thermal

/-!
# When does the imaginary time shift determine a temperature?

For a finite system the operator order condition on all matrix units
already singles out the Gibbs state. A period of one scalar function would
give much less information. Separately, a normalized pair distribution
obeying the continued mode ratio has the full Gibbs law.
-/
namespace FromAxioms.ThermalCriterion
open Matrix Thermal Real
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → ℝ) (ℏ k T : ℝ) (ρ : Matrix ι ι ℂ)

def OrderSwap : Prop :=
  ∀ X Y : Matrix ι ι ℂ,
    (ρ * evolve E ℏ (0 - (ℏ / (k*T) : ℝ) * Complex.I) X * Y).trace =
      (ρ * Y * evolve E ℏ 0 X).trace

theorem intertwine (h : OrderSwap E ℏ k T ρ) (X : Matrix ι ι ℂ) :
    ρ * evolve E ℏ (0 - (ℏ / (k*T) : ℝ) * Complex.I) X = X * ρ := by
  have he : evolve E ℏ 0 X = X := by ext; simp [evolve]
  ext i j
  have hw := h X (single j i 1)
  rw [he, trace_mul_cycle ρ (single j i 1) X, trace_mul_single, trace_mul_single] at hw
  simpa using hw

def factor (i j : ι) := Complex.exp ((E i - E j : ℂ) *
  (0 - (ℏ / (k*T) : ℝ) * Complex.I) * Complex.I / ℏ)

theorem units (h : OrderSwap E ℏ k T ρ) (i j : ι) :
    ρ * single i j (factor E ℏ k T i j) = single i j 1 * ρ := by
  have he : evolve E ℏ (0 - (ℏ / (k*T) : ℝ) * Complex.I) (single i j 1) =
      single i j (factor E ℏ k T i j) := by
    ext r s
    by_cases ht : i = r ∧ j = s
    · obtain ⟨rfl,rfl⟩ := ht
      simp [evolve,factor]
    · simp [evolve,single_apply,ht]
  rw [← he, intertwine E ℏ k T ρ h]

theorem weights (h : OrderSwap E ℏ k T ρ) (i j : ι) :
    ρ i i * factor E ℏ k T i j = ρ j j := by
  have he := congrArg (fun A : Matrix ι ι ℂ => A i j) (units E ℏ k T ρ h i j)
  simpa only [mul_single_apply_same, single_mul_apply_same, one_mul] using he

variable [Nonempty ι]

/-- A single imaginary shift, tested on all pairs of observables at time
zero, fixes every matrix entry even when the energies have degeneracies. -/
theorem order_iff_gibbs (hh : 0 < ℏ) (hk : 0 < k) (ht : 0 < T) (tr : ρ.trace = 1) :
    OrderSwap E ℏ k T ρ ↔ ρ = density E k T := by
  have hb : OrderSwap E ℏ k T (density E k T) :=
    fun X Y => (kms_boundary E hk ht hh 0 X Y).2.2
  refine ⟨fun h => ?_, fun he => he.symm ▸ hb⟩
  let τ := density E k T
  have tr' : τ.trace = 1 := (density_state E k T).2
  ext i j
  by_cases he : i = j
  · subst j
    have cross (j : ι) : ρ i i * τ j j = τ i i * ρ j j := by
      rw [← weights E ℏ k T τ hb i j, ← weights E ℏ k T ρ h i j]
      ring
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => cross j
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    change ρ i i * τ.trace = τ i i * ρ.trace at hs
    rw [tr,tr',mul_one,mul_one] at hs
    exact hs
  · have hu := congrArg (fun A : Matrix ι ι ℂ => A i j) (units E ℏ k T ρ h j j)
    simp only [mul_single_apply_same, single_mul_apply_of_ne _ _ _ _ _ he] at hu
    have hz := (mul_eq_zero.mp hu).resolve_right (Complex.exp_ne_zero _)
    simpa [density, diagonal_apply, he] using hz

/-- Adjacent probabilities in a pair state are determined by the squared
ratio of the continued modes. Normalization fixes the ground probability. -/
theorem distribution (x μ : ℝ) (hx : 0 < x) (hm : 0 < μ) (p : ℕ → ℝ)
    (hn : HasSum p 1)
    (pairs : ∀ n, p (n+1) * ‖(x : ℂ) ^ (Complex.I * (μ : ℂ))‖^2 =
      p n * ‖((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ))‖^2) :
    p = modeWeight (2 * π * μ) ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) (1 / (Real.exp (2 * π * μ) - 1)) := by
  let b := 2 * π * μ
  have hb : 0 < b := by unfold b; positivity
  have step (n : ℕ) : p (n+1) = p n * exp (-b) := by
    have h := pairs n
    rw [Unruh.mode_weight_ratio x μ hx, Unruh.norm_cpow_I_of_pos x μ hx, one_pow, mul_one, mul_one] at h
    exact h
  have recu (n : ℕ) : p n = p 0 * exp (-b)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih, pow_succ, mul_assoc]
  have he := (mode_sums hb).1.mul_left (p 0)
  have hp := hn.mul_left (1 - exp (-b))
  have eq : (fun n => p 0 * modeWeight b n) = (fun n => (1 - exp (-b)) * p n) := by
    funext n
    rw [recu n, modeWeight]
    ring
  rw [eq, mul_one] at he
  rw [mul_one] at hp
  have h0 := he.unique hp
  have hall : p = modeWeight b := by funext n; rw [recu n, h0]; rfl
  exact ⟨hall, by rw [hall]; exact (mode_sums hb).2⟩

end
end FromAxioms.ThermalCriterion
