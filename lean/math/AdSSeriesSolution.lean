import math.AdSSeriesCausal

/-!
# The formal power series solution of the regular Einstein–scalar system

For every real `c` this file constructs two formal power series `psi c` and `chi c` in `t` and
`y` that solve the evolution equations of the regular system of `AdSRegularSystem`, with the
metric functions given by the formulas of `AdSSeriesSystem`:

* (F7) at `t = 0`: `Ψ = c` (a constant, the lowest linear mode) and `χ = 0`
  (`coeff₂_psi_zero`, `coeff₂_chi_zero`);
* (F1) `∂_t Ψ = a χ` (`psi_equation`);
* (F2) `∂_t χ = 8 a g + 4 y ∂_y (a g)` (`chi_equation`),

where `a = a (psi c) (chi c)` and `g = g (psi c)`. The coefficient forms `psi_coeff₂_succ` and
`chi_coeff₂_succ` say that `m + 1` times the coefficient of `tᵐ⁺¹` is the coefficient of `tᵐ` of
the right-hand side.

The construction is the recursion of the Cauchy–Kovalevskaya method. A pair of truncations
`approx c M`, polynomials of degree at most `M` in `t`, is defined by recursion on `M`: the new
coefficient of `tᴹ⁺¹` is `1/(M+1)` times the coefficient of `tᴹ` of the right-hand sides at the
previous pair. The series `psi c`, `chi c` collect these coefficients. They solve the equations
because the coefficient of `tᴹ` of the right-hand sides only depends on the coefficients up to
`tᴹ` (`AdSSeriesCausal`).

The formal solution is unique: formal series with the same data that solve the two evolution
equations are `psi c` and `chi c` (`solution_unique`). The equations are also given in first
order forms: the evolution of `g` and of `∂_y Ψ` (`g_equation`, `dy_psi_equation`), and (F2) with
the derivative of `a g` expanded (`chi_equation_expanded`).

Exact checks: with `c = 0` both series vanish; the coefficient of `t` in `Ψ` vanishes; at the
centre `y = 0` the coefficient of `t` in `χ` is `-16 c` and that of `t²` in `Ψ` is `-8 c`, the
start of `c cos 4t`.

Not proved here: convergence of the series, and anything about the sums as functions. These are
formal identities only.
-/
namespace Theory.AdSSeries
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-! ## The right-hand sides of the evolution equations -/

/-- The right-hand side of `∂_t Ψ = a χ`. -/
def psiRhs (Ψ χ : Formal) : Formal := a Ψ χ * χ

/-- The right-hand side of `∂_t χ = 8 a g + 4 y ∂_y (a g)`. -/
def chiRhs (Ψ χ : Formal) : Formal := 8 * (a Ψ χ * g Ψ) + 4 * Y * dy (a Ψ χ * g Ψ)

/-- The right-hand side for `Ψ` at order `M` only depends on `Ψ`, `χ` up to order `M`. -/
theorem eqT_psiRhs {M : ℕ} {Ψ Ψ' χ χ' : Formal} (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') :
    EqT M (psiRhs Ψ χ) (psiRhs Ψ' χ') := by
  unfold psiRhs
  exact eqT_mul (eqT_a h hχ) hχ

/-- The right-hand side for `χ` at order `M` only depends on `Ψ`, `χ` up to order `M`. -/
theorem eqT_chiRhs {M : ℕ} {Ψ Ψ' χ χ' : Formal} (h : EqT M Ψ Ψ') (hχ : EqT M χ χ') :
    EqT M (chiRhs Ψ χ) (chiRhs Ψ' χ') := by
  unfold chiRhs
  exact eqT_add (eqT_mul (eqT_refl M 8) (eqT_mul (eqT_a h hχ) (eqT_g h)))
    (eqT_mul (eqT_refl M (4 * Y)) (eqT_dy (eqT_mul (eqT_a h hχ) (eqT_g h))))

/-- The right-hand side for `Ψ` vanishes at the zero pair. -/
theorem psiRhs_zero : psiRhs 0 0 = 0 := by
  unfold psiRhs
  rw [mul_zero]

/-- The right-hand side for `χ` vanishes at the zero pair. -/
theorem chiRhs_zero : chiRhs 0 0 = 0 := by
  unfold chiRhs
  rw [g_zero, mul_zero, mul_zero, dy_zero, mul_zero, add_zero]

/-- The terms free of `y` of the right-hand side of the equation for `χ`. -/
theorem coeff₂_chiRhs_zero (Ψ χ : Formal) (m : ℕ) :
    coeff₂ (8 * (a Ψ χ * g Ψ) + 4 * Y * dy (a Ψ χ * g Ψ)) m 0 = 8 * coeff₂ (g Ψ) m 0 := by
  have h8 : (8 : Formal) = const 8 := (const_ofNat 8).symm
  have h : (4 : Formal) * Y * dy (a Ψ χ * g Ψ) = Y * (4 * dy (a Ψ χ * g Ψ)) := by ring
  rw [coeff₂_add, h, coeff₂_Y_mul_zero, add_zero, h8, coeff₂_const_mul, coeff₂_a_mul_zero]

/-! ## The truncated solutions -/

/-- One step of the recursion. The new pair has the same coefficients of `tᵐ` for `m ≤ M`. Its
coefficient of `tᴹ⁺¹` is `1/(M+1)` times the coefficient of `tᴹ` of the right-hand sides at the
old pair, and its higher coefficients vanish. -/
def step (M : ℕ) (V : Formal × Formal) : Formal × Formal :=
  (PowerSeries.mk fun m => if m ≤ M then PowerSeries.coeff m V.1
      else if m = M + 1 then
        PowerSeries.C (((M : ℝ) + 1)⁻¹) * PowerSeries.coeff M (psiRhs V.1 V.2)
      else 0,
   PowerSeries.mk fun m => if m ≤ M then PowerSeries.coeff m V.2
      else if m = M + 1 then
        PowerSeries.C (((M : ℝ) + 1)⁻¹) * PowerSeries.coeff M (chiRhs V.1 V.2)
      else 0)

/-- The truncated solutions. `approx c 0` is the initial data `Ψ = c`, `χ = 0`, and each step adds
the next power of `t`. -/
def approx (c : ℝ) : ℕ → Formal × Formal
  | 0 => (const c, 0)
  | M + 1 => step M (approx c M)

/-- The formal solution `Ψ`: its coefficient of `tᵐ` is that of the `m`-th truncation. -/
def psi (c : ℝ) : Formal := PowerSeries.mk fun m => PowerSeries.coeff m (approx c m).1

/-- The formal solution `χ`: its coefficient of `tᵐ` is that of the `m`-th truncation. -/
def chi (c : ℝ) : Formal := PowerSeries.mk fun m => PowerSeries.coeff m (approx c m).2

/-- The first series of a step, written out. -/
theorem step_fst (M : ℕ) (V : Formal × Formal) : (step M V).1 =
    PowerSeries.mk fun m => if m ≤ M then PowerSeries.coeff m V.1
      else if m = M + 1 then
        PowerSeries.C (((M : ℝ) + 1)⁻¹) * PowerSeries.coeff M (psiRhs V.1 V.2)
      else 0 := rfl

/-- The second series of a step, written out. -/
theorem step_snd (M : ℕ) (V : Formal × Formal) : (step M V).2 =
    PowerSeries.mk fun m => if m ≤ M then PowerSeries.coeff m V.2
      else if m = M + 1 then
        PowerSeries.C (((M : ℝ) + 1)⁻¹) * PowerSeries.coeff M (chiRhs V.1 V.2)
      else 0 := rfl

/-- The truncation of order `0` of `Ψ` is the constant `c`. -/
theorem approx_zero_fst (c : ℝ) : (approx c 0).1 = const c := rfl

/-- The truncation of order `0` of `χ` is zero. -/
theorem approx_zero_snd (c : ℝ) : (approx c 0).2 = 0 := rfl

/-- The truncation of order `M + 1` is one step from the truncation of order `M`. -/
theorem approx_succ (c : ℝ) (M : ℕ) : approx c (M + 1) = step M (approx c M) := rfl

/-- A step keeps the coefficients of `tᵐ` with `m ≤ M` of the first series. -/
theorem coeff_step_fst_of_le (M : ℕ) (V : Formal × Formal) {m : ℕ} (h : m ≤ M) :
    PowerSeries.coeff m (step M V).1 = PowerSeries.coeff m V.1 := by
  rw [step_fst, PowerSeries.coeff_mk, ite_eq_left h]

/-- A step keeps the coefficients of `tᵐ` with `m ≤ M` of the second series. -/
theorem coeff_step_snd_of_le (M : ℕ) (V : Formal × Formal) {m : ℕ} (h : m ≤ M) :
    PowerSeries.coeff m (step M V).2 = PowerSeries.coeff m V.2 := by
  rw [step_snd, PowerSeries.coeff_mk, ite_eq_left h]

/-- The coefficient of `tᴹ⁺¹` of the first series after a step. -/
theorem coeff_step_fst_succ (M : ℕ) (V : Formal × Formal) :
    PowerSeries.coeff (M + 1) (step M V).1 =
      PowerSeries.C (((M : ℝ) + 1)⁻¹) * PowerSeries.coeff M (psiRhs V.1 V.2) := by
  rw [step_fst, PowerSeries.coeff_mk, ite_eq_right (by omega : ¬(M + 1 ≤ M)), ite_eq_left rfl]

/-- The coefficient of `tᴹ⁺¹` of the second series after a step. -/
theorem coeff_step_snd_succ (M : ℕ) (V : Formal × Formal) :
    PowerSeries.coeff (M + 1) (step M V).2 =
      PowerSeries.C (((M : ℝ) + 1)⁻¹) * PowerSeries.coeff M (chiRhs V.1 V.2) := by
  rw [step_snd, PowerSeries.coeff_mk, ite_eq_right (by omega : ¬(M + 1 ≤ M)), ite_eq_left rfl]

/-- The truncation of order `M` has the coefficients of `psi c` up to `tᴹ`. -/
theorem coeff_approx_fst (c : ℝ) {m M : ℕ} (h : m ≤ M) :
    PowerSeries.coeff m (approx c M).1 = PowerSeries.coeff m (psi c) := by
  induction M, h using Nat.le_induction with
  | base =>
    unfold psi
    rw [PowerSeries.coeff_mk]
  | succ M hM ih => rw [approx_succ, coeff_step_fst_of_le M _ hM, ih]

/-- The truncation of order `M` has the coefficients of `chi c` up to `tᴹ`. -/
theorem coeff_approx_snd (c : ℝ) {m M : ℕ} (h : m ≤ M) :
    PowerSeries.coeff m (approx c M).2 = PowerSeries.coeff m (chi c) := by
  induction M, h using Nat.le_induction with
  | base =>
    unfold chi
    rw [PowerSeries.coeff_mk]
  | succ M hM ih => rw [approx_succ, coeff_step_snd_of_le M _ hM, ih]

/-- The truncation of order `M` agrees with `psi c` up to `tᴹ`. -/
theorem eqT_approx_fst (c : ℝ) (M : ℕ) : EqT M (approx c M).1 (psi c) :=
  fun _ hm => coeff_approx_fst c hm

/-- The truncation of order `M` agrees with `chi c` up to `tᴹ`. -/
theorem eqT_approx_snd (c : ℝ) (M : ℕ) : EqT M (approx c M).2 (chi c) :=
  fun _ hm => coeff_approx_snd c hm

/-! ## The recursion for the coefficients -/

/-- The coefficient of `tᵐ⁺¹` in `Ψ` is `1/(m+1)` times the coefficient of `tᵐ` in `a χ`. -/
theorem coeff_psi_succ (c : ℝ) (m : ℕ) : PowerSeries.coeff (m + 1) (psi c) =
    PowerSeries.C (((m : ℝ) + 1)⁻¹) * PowerSeries.coeff m (psiRhs (psi c) (chi c)) := by
  rw [← coeff_approx_fst c (le_refl (m + 1)), approx_succ, coeff_step_fst_succ,
    eqT_psiRhs (eqT_approx_fst c m) (eqT_approx_snd c m) m le_rfl]

/-- The coefficient of `tᵐ⁺¹` in `χ` is `1/(m+1)` times the coefficient of `tᵐ` in the
right-hand side `8 a g + 4 y ∂_y (a g)`. -/
theorem coeff_chi_succ (c : ℝ) (m : ℕ) : PowerSeries.coeff (m + 1) (chi c) =
    PowerSeries.C (((m : ℝ) + 1)⁻¹) * PowerSeries.coeff m (chiRhs (psi c) (chi c)) := by
  rw [← coeff_approx_snd c (le_refl (m + 1)), approx_succ, coeff_step_snd_succ,
    eqT_chiRhs (eqT_approx_fst c m) (eqT_approx_snd c m) m le_rfl]

/-- The recursion for `Ψ` in truncated form: the coefficient of `tᵐ⁺¹` is computed from the
truncations of `Ψ` and `χ` at order `m`. -/
theorem coeff_psi_succ_truncT (c : ℝ) (m : ℕ) : PowerSeries.coeff (m + 1) (psi c) =
    PowerSeries.C (((m : ℝ) + 1)⁻¹) *
      PowerSeries.coeff m (psiRhs (truncT m (psi c)) (truncT m (chi c))) := by
  rw [coeff_psi_succ, eqT_psiRhs (eqT_truncT m (psi c)) (eqT_truncT m (chi c)) m le_rfl]

/-- The recursion for `χ` in truncated form. -/
theorem coeff_chi_succ_truncT (c : ℝ) (m : ℕ) : PowerSeries.coeff (m + 1) (chi c) =
    PowerSeries.C (((m : ℝ) + 1)⁻¹) *
      PowerSeries.coeff m (chiRhs (truncT m (psi c)) (truncT m (chi c))) := by
  rw [coeff_chi_succ, eqT_chiRhs (eqT_truncT m (psi c)) (eqT_truncT m (chi c)) m le_rfl]

/-- The constants `m + 1` and `1/(m + 1)` are inverse to each other. -/
theorem C_mul_C_inv (m : ℕ) :
    PowerSeries.C ((m : ℝ) + 1) * PowerSeries.C (((m : ℝ) + 1)⁻¹) = (1 : PowerSeries ℝ) := by
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [← map_mul, mul_inv_cancel₀ h, map_one]

/-- (F1) with the right-hand side written as `psiRhs`. -/
theorem psi_equation' (c : ℝ) : dt (psi c) = psiRhs (psi c) (chi c) := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_dt, coeff_psi_succ, ← mul_assoc, C_mul_C_inv, one_mul]

/-- (F2) with the right-hand side written as `chiRhs`. -/
theorem chi_equation' (c : ℝ) : dt (chi c) = chiRhs (psi c) (chi c) := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_dt, coeff_chi_succ, ← mul_assoc, C_mul_C_inv, one_mul]

/-! ## The evolution equations: (F1), (F2), (F7) -/

/-- (F1) The formal series solve `∂_t Ψ = a χ`. -/
theorem psi_equation (c : ℝ) : dt (psi c) = a (psi c) (chi c) * chi c :=
  psi_equation' c

/-- (F2) The formal series solve `∂_t χ = 8 a g + 4 y ∂_y (a g)`. -/
theorem chi_equation (c : ℝ) : dt (chi c) =
    8 * (a (psi c) (chi c) * g (psi c)) + 4 * Y * dy (a (psi c) (chi c) * g (psi c)) :=
  chi_equation' c

/-- The coefficient of `t⁰` of `psi c` is the constant `c`. -/
theorem coeff_psi_zero (c : ℝ) : PowerSeries.coeff 0 (psi c) = PowerSeries.C c := by
  unfold psi
  rw [PowerSeries.coeff_mk, approx_zero_fst, coeff_const, ite_eq_left rfl]

/-- The coefficient of `t⁰` of `chi c` is zero. -/
theorem coeff_chi_zero (c : ℝ) : PowerSeries.coeff 0 (chi c) = 0 := by
  unfold chi
  rw [PowerSeries.coeff_mk, approx_zero_snd, map_zero]

/-- (F7) At `t = 0` the series `Ψ` is the constant `c`. -/
theorem coeff₂_psi_zero (c : ℝ) (n : ℕ) : coeff₂ (psi c) 0 n = if n = 0 then c else 0 := by
  unfold coeff₂
  rw [coeff_psi_zero, PowerSeries.coeff_C]

/-- (F7) At `t = 0` the series `χ` vanishes. -/
theorem coeff₂_chi_zero (c : ℝ) (n : ℕ) : coeff₂ (chi c) 0 n = 0 := by
  unfold coeff₂
  rw [coeff_chi_zero, map_zero]

/-- (F1) in coefficient form: `m + 1` times the coefficient of `tᵐ⁺¹` of `Ψ` is the coefficient
of `tᵐ` of `a χ`. -/
theorem psi_coeff_succ (c : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) • PowerSeries.coeff (m + 1) (psi c) =
      PowerSeries.coeff m (a (psi c) (chi c) * chi c) := by
  rw [PowerSeries.smul_eq_C_mul, ← coeff_dt, psi_equation]

/-- (F2) in coefficient form: `m + 1` times the coefficient of `tᵐ⁺¹` of `χ` is the coefficient
of `tᵐ` of `8 a g + 4 y ∂_y (a g)`. -/
theorem chi_coeff_succ (c : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) • PowerSeries.coeff (m + 1) (chi c) =
      PowerSeries.coeff m (8 * (a (psi c) (chi c) * g (psi c)) +
        4 * Y * dy (a (psi c) (chi c) * g (psi c))) := by
  rw [PowerSeries.smul_eq_C_mul, ← coeff_dt, chi_equation]

/-- (F1) for the coefficients of `tᵐ yⁿ`. -/
theorem psi_coeff₂_succ (c : ℝ) (m n : ℕ) :
    ((m : ℝ) + 1) * coeff₂ (psi c) (m + 1) n = coeff₂ (a (psi c) (chi c) * chi c) m n := by
  rw [← coeff₂_dt, psi_equation]

/-- (F2) for the coefficients of `tᵐ yⁿ`. -/
theorem chi_coeff₂_succ (c : ℝ) (m n : ℕ) :
    ((m : ℝ) + 1) * coeff₂ (chi c) (m + 1) n =
      coeff₂ (8 * (a (psi c) (chi c) * g (psi c)) +
        4 * Y * dy (a (psi c) (chi c) * g (psi c))) m n := by
  rw [← coeff₂_dt, chi_equation]

/-! ## First order forms -/

/-- The evolution of `g`: `∂_t g = (1 - y) ∂_y (a χ) - 2 a χ`. -/
theorem g_equation (c : ℝ) : dt (g (psi c)) =
    (1 - Y) * dy (a (psi c) (chi c) * chi c) - 2 * (a (psi c) (chi c) * chi c) := by
  rw [dt_g, psi_equation]
  rfl

/-- The evolution of `∂_y Ψ`: `∂_t ∂_y Ψ = ∂_y (a χ)`. -/
theorem dy_psi_equation (c : ℝ) : dt (dy (psi c)) = dy (a (psi c) (chi c) * chi c) := by
  rw [← dy_dt, psi_equation]

/-- (F2) with the derivative of `a g` expanded. No derivative of `a` remains, and `Ψ` enters
through `Ψ`, `∂_y Ψ` and `∂_y² Ψ`. -/
theorem chi_equation_expanded (c : ℝ) : dt (chi c) =
    8 * (a (psi c) (chi c) * g (psi c)) +
      4 * Y * ((1 - Y) * (1 + Y) * J2 (kt (psi c) (chi c)) * g (psi c) +
        a (psi c) (chi c) * ((1 - Y) * dy (dy (psi c)) - 3 * dy (psi c))) := by
  rw [chi_equation, dy_a_mul_g]

/-! ## Uniqueness -/

/-- The constants `1/(m + 1)` and `m + 1` are inverse to each other. -/
theorem C_inv_mul_C (m : ℕ) :
    PowerSeries.C (((m : ℝ) + 1)⁻¹) * PowerSeries.C ((m : ℝ) + 1) = (1 : PowerSeries ℝ) := by
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [← map_mul, inv_mul_cancel₀ h, map_one]

/-- The constant `m + 1` can be cancelled from a product. -/
theorem C_mul_left_cancel (m : ℕ) {x y : PowerSeries ℝ}
    (h : PowerSeries.C ((m : ℝ) + 1) * x = PowerSeries.C ((m : ℝ) + 1) * y) : x = y := by
  have hx : ∀ z : PowerSeries ℝ,
      PowerSeries.C (((m : ℝ) + 1)⁻¹) * (PowerSeries.C ((m : ℝ) + 1) * z) = z := fun z => by
    rw [← mul_assoc, C_inv_mul_C, one_mul]
  rw [← hx x, h, hx y]

/-- Two series that agree up to `tᴹ`, and whose derivatives in `t` agree up to `tᴹ`, agree up to
`tᴹ⁺¹`. -/
theorem eqT_succ_of_dt {M : ℕ} {U V : Formal} (h : EqT M U V) (hd : EqT M (dt U) (dt V)) :
    EqT (M + 1) U V := by
  intro m hm
  rcases Nat.lt_or_ge m (M + 1) with hlt | hge
  · exact h m (by omega)
  · have hm' : m = M + 1 := by omega
    have h1 := hd M le_rfl
    rw [coeff_dt, coeff_dt] at h1
    rw [hm']
    exact C_mul_left_cancel M h1

/-- Two formal solutions of the evolution equations with the same data at `t = 0` agree to every
order in `t`. -/
theorem eqT_of_solutions {Ψ χ Ψ' χ' : Formal}
    (h0 : PowerSeries.coeff 0 Ψ = PowerSeries.coeff 0 Ψ')
    (h0' : PowerSeries.coeff 0 χ = PowerSeries.coeff 0 χ')
    (h1 : dt Ψ = psiRhs Ψ χ) (h2 : dt χ = chiRhs Ψ χ)
    (h1' : dt Ψ' = psiRhs Ψ' χ') (h2' : dt χ' = chiRhs Ψ' χ') (M : ℕ) :
    EqT M Ψ Ψ' ∧ EqT M χ χ' := by
  induction M with
  | zero =>
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have hm0 : m = 0 := by omega
      rw [hm0]
      exact h0
    · have hm0 : m = 0 := by omega
      rw [hm0]
      exact h0'
  | succ M ih =>
    refine ⟨eqT_succ_of_dt ih.1 ?_, eqT_succ_of_dt ih.2 ?_⟩
    · rw [h1, h1']
      exact eqT_psiRhs ih.1 ih.2
    · rw [h2, h2']
      exact eqT_chiRhs ih.1 ih.2

/-- Series that agree to every order in `t` are equal. -/
theorem eq_of_eqT {U V : Formal} (h : ∀ M, EqT M U V) : U = V :=
  PowerSeries.ext fun m => h m m le_rfl

/-- Uniqueness: formal series with the data (F7) that solve (F1) and (F2) are the series
`psi c` and `chi c`. -/
theorem solution_unique (c : ℝ) {Ψ χ : Formal}
    (hΨ : ∀ n, coeff₂ Ψ 0 n = if n = 0 then c else 0) (hχ : ∀ n, coeff₂ χ 0 n = 0)
    (h1 : dt Ψ = a Ψ χ * χ)
    (h2 : dt χ = 8 * (a Ψ χ * g Ψ) + 4 * Y * dy (a Ψ χ * g Ψ)) :
    Ψ = psi c ∧ χ = chi c := by
  have h0 : PowerSeries.coeff 0 Ψ = PowerSeries.coeff 0 (psi c) :=
    PowerSeries.ext fun n => (hΨ n).trans (coeff₂_psi_zero c n).symm
  have h0' : PowerSeries.coeff 0 χ = PowerSeries.coeff 0 (chi c) :=
    PowerSeries.ext fun n => (hχ n).trans (coeff₂_chi_zero c n).symm
  have h1' : dt Ψ = psiRhs Ψ χ := h1
  have h2' : dt χ = chiRhs Ψ χ := h2
  have h := eqT_of_solutions h0 h0' h1' h2' (psi_equation' c) (chi_equation' c)
  exact ⟨eq_of_eqT fun M => (h M).1, eq_of_eqT fun M => (h M).2⟩

/-! ## Exact checks -/

/-- A step from the zero pair gives the zero pair. -/
theorem step_zero (M : ℕ) : step M ((0 : Formal), (0 : Formal)) = (0, 0) := by
  refine Prod.ext ?_ ?_
  · refine PowerSeries.ext fun m => ?_
    rw [step_fst, PowerSeries.coeff_mk]
    simp only [psiRhs_zero, map_zero, mul_zero, ite_self]
  · refine PowerSeries.ext fun m => ?_
    rw [step_snd, PowerSeries.coeff_mk]
    simp only [chiRhs_zero, map_zero, mul_zero, ite_self]

/-- With `c = 0` all truncations vanish. -/
theorem approx_zero_eq (M : ℕ) : approx 0 M = (0, 0) := by
  induction M with
  | zero => exact Prod.ext const_zero rfl
  | succ M ih => rw [approx_succ, ih, step_zero]

/-- With the data `c = 0` the formal solution is zero. -/
theorem psi_zero : psi 0 = 0 := by
  refine PowerSeries.ext fun m => ?_
  have h : (approx 0 m).1 = 0 := congrArg Prod.fst (approx_zero_eq m)
  unfold psi
  rw [PowerSeries.coeff_mk, h]

/-- With the data `c = 0` the formal solution is zero. -/
theorem chi_zero : chi 0 = 0 := by
  refine PowerSeries.ext fun m => ?_
  have h : (approx 0 m).2 = 0 := congrArg Prod.snd (approx_zero_eq m)
  unfold chi
  rw [PowerSeries.coeff_mk, h]

/-- `Ψ` has no term linear in `t`, because `χ` vanishes at `t = 0`. -/
theorem coeff_psi_one (c : ℝ) : PowerSeries.coeff 1 (psi c) = 0 := by
  have h : PowerSeries.coeff 0 (psiRhs (psi c) (chi c)) = 0 := by
    unfold psiRhs
    refine (PowerSeries.coeff_mul 0 _ _).trans (Finset.sum_eq_zero fun p hp => ?_)
    have hp' : p.1 + p.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 : p.2 = 0 := by omega
    rw [h2, coeff_chi_zero, mul_zero]
  have h' := coeff_psi_succ c 0
  rw [h, mul_zero] at h'
  exact h'

/-- Exact check: at the centre `y = 0` the coefficient of `t` in `χ` is `-16 c`. -/
theorem coeff₂_chi_one_zero (c : ℝ) : coeff₂ (chi c) 1 0 = -16 * c := by
  have h := chi_coeff₂_succ c 0 0
  have h1 : coeff₂ (psi c) 0 1 = 0 := by
    rw [coeff₂_psi_zero, ite_eq_right (by decide : ¬((1 : ℕ) = 0))]
  have h0 : coeff₂ (psi c) 0 0 = c := by rw [coeff₂_psi_zero, ite_eq_left rfl]
  rw [coeff₂_chiRhs_zero, coeff₂_g_zero, h1, h0] at h
  norm_num at h
  linarith

/-- Exact check: at the centre `y = 0` the coefficient of `t²` in `Ψ` is `-8 c`. The lowest mode
starts like `c cos 4t = c (1 - 8 t² + ⋯)`. -/
theorem coeff₂_psi_two_zero (c : ℝ) : coeff₂ (psi c) 2 0 = -8 * c := by
  have h := psi_coeff₂_succ c 1 0
  rw [coeff₂_a_mul_zero, coeff₂_chi_one_zero] at h
  norm_num at h
  linarith

end
end Theory.AdSSeries
