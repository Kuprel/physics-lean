import FromAxioms.SpinTwoReduction
import FromAxioms.SpinTwoSource

/-!
# Evaluating the normalized spin-two action on real waves

Use sine and cosine phases on the smooth four-dimensional chart. Adding
the two phase-shifted densities gives the action per squared mode amplitude
since the squared profiles add to one. The relative sign between the
metric and connection profiles follows from their derivatives.
-/
namespace FromAxioms.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse

open scoped ContDiff
abbrev Scalar := SmoothFn 4
abbrev Table := Mat 4 Scalar
abbrev Coeff := Conn 4 Scalar

def ev (x : Vec) : Scalar →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def phase (k : Vec) (φ : ℝ) (x : Vec) := k ⬝ᵥ x + φ

def sine (k : Vec) (φ : ℝ) : Scalar :=
  ⟨fun x => Real.sin (phase k φ x), by
    change ContDiff ℝ ∞ (fun x => Real.sin (phase k φ x))
    unfold phase dotProduct
    fun_prop⟩

def cosine (k : Vec) (φ : ℝ) : Scalar :=
  ⟨fun x => Real.cos (phase k φ x), by
    change ContDiff ℝ ∞ (fun x => Real.cos (phase k φ x))
    unfold phase dotProduct
    fun_prop⟩

def mode (f : Scalar) (H : Tensor) : Table := of fun i j => H i j • f

def oscillation (k : Vec) (φ : ℝ) (C : Connection) : Coeff :=
  fun d => mode (sine k φ) (C d)

theorem sine_derivative (k : Vec) (φ : ℝ) (x : Vec) (i : Fin 4) :
    ev x (smoothD 4 i (sine k φ)) = k i * Real.cos (phase k φ x) := by
  let L : Vec →L[ℝ] ℝ := ∑ j, k j • ContinuousLinearMap.proj j
  have eval (y : Vec) : L y = k ⬝ᵥ y := by
    simp [L, dotProduct, _root_.sum_apply]
  have hd : HasFDerivAt (phase k φ) L x := by
    have he : phase k φ = fun y => L y + φ := by funext y; rw [eval, phase]
    rw [he]
    exact L.hasFDerivAt.add_const _
  change fderiv ℝ (fun y => Real.sin (phase k φ y)) x (Pi.single i 1) = _
  rw [hd.sin.fderiv, _root_.smul_apply, eval]
  simp [dotProduct, Pi.single_apply, mul_comm]

theorem mode_at (x : Vec) (f : Scalar) (H : Tensor) :
    (mode f H).map (ev x) = ev x f • H := by
  ext i j
  simp [mode, mul_comm]

theorem pair_at (x : Vec) (X Y : Table) :
    ev x (pair X Y) = pair (X.map (ev x)) (Y.map (ev x)) := by
  simp [pair, map_sum]

theorem product_at (x : Vec) (Γ : Coeff) :
    (product Γ Γ).map (ev x) = product (fun i => (Γ i).map (ev x))
      (fun i => (Γ i).map (ev x)) := by
  ext i j
  simp [product, Matrix.mul_apply, map_sum]

theorem linear_at (k : Vec) (φ : ℝ) (x : Vec) (C : Connection) :
    (linear (smoothD 4) (oscillation k φ C)).map (ev x) =
      Real.cos (phase k φ x) • linearRicci k C := by
  ext i j
  simp only [linear, Matrix.map_apply, of_apply, oscillation, mode,
    map_sum, map_sub, Derivation.map_smul, map_smul, sine_derivative, smul_eq_mul,
    Matrix.smul_apply, entry, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def wave (κ : ℝ) (k : Vec) (h : Field) (C : Connection) (φ : ℝ) : Scalar :=
  SpinTwoSource.quadratic (smoothD 4) (oscillation k φ C) κ
    (mode 1 flat) (mode (cosine k φ) (density h))

theorem evaluate (κ : ℝ) (k : Vec) (h : Field) (C : Connection) (φ : ℝ) (x : Vec) :
    ev x (wave κ k h C φ) = SpinTwoSource.scale κ *
      (Real.cos (phase k φ x) ^ 2 * mixed k h C +
       Real.sin (phase k φ x) ^ 2 * bilinear C C) := by
  have sq (u : ℝ) : product (fun i => u • C i) (fun i => u • C i) =
      (u ^ 2) • product C C := by
    ext i j
    simp only [product, of_apply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [wave, SpinTwoSource.quadratic, free, map_smul, smul_eq_mul, map_add, pair_at, pair_at,
    mode_at, mode_at, linear_at, product_at, map_one, one_smul]
  simp only [oscillation, mode_at, sq]
  rw [pair_smul, pair_comm (density h), pair_smul, pair_comm flat, pair_smul,
    pair_comm (linearRicci k C), pair_comm (product C C)]
  change _ * (Real.cos (phase k φ x) * _ +
    Real.sin (phase k φ x) ^ 2 * _) = _
  unfold mixed bilinear
  ring

/-- The two real quadratures give the normalized quadratic form directly. -/
def physical (κ : ℝ) (k : Vec) (h : Field) (C : Connection) (x : Vec) :=
  ev x (wave κ k h C 0 + wave κ k h C (Real.pi / 2))

theorem physical_eq (κ : ℝ) (k : Vec) (h : Field) (C : Connection) (x : Vec) :
    physical κ k h C x = SpinTwoSource.scale κ * action k h C := by
  simp only [physical, map_add, evaluate, phase, add_zero, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, neg_sq, action]
  linear_combination SpinTwoSource.scale κ * (mixed k h C + bilinear C C) *
    Real.sin_sq_add_cos_sq (k ⬝ᵥ x)


/-- The condition for a stationary connection is derived with the physical
scale in place. A nonzero coupling is sufficient. -/
theorem stationary_iff {κ : ℝ} (hκ : κ ≠ 0) (k : Vec) (h : Field) (C : Connection) (x : Vec) :
    (TorsionFree C ∧ ∀ P : Connection, TorsionFree P →
      HasDerivAt (fun t : ℝ => physical κ k h (C + t • P) x) 0 0) ↔ Stationary k h C := by
  have hn : SpinTwoSource.scale κ ≠ 0 := by
    unfold SpinTwoSource.scale
    exact inv_ne_zero (mul_ne_zero two_ne_zero hκ)
  simp only [physical_eq, Stationary]
  apply and_congr_right
  intro _
  refine forall_congr' fun P => imp_congr_right fun _ => ?_
  constructor
  · intro hv
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] using!
      hv.const_mul (SpinTwoSource.scale κ)⁻¹
  · intro hv
    simpa using! hv.const_mul (SpinTwoSource.scale κ)

/-- Value at every stationary connection, with the coefficient inherited
from the gravitational action. -/
theorem reduced {k : Vec} {h : Field} {C : Connection} (hh : Sym h)
    (hc : Stationary k h C) (κ : ℝ) (x : Vec) :
    physical κ k h C x = -((4*κ)⁻¹ * FierzPauli.free k h) := by
  rw [physical_eq, hc.reduced hh, SpinTwoSource.scale]
  simp only [_root_.mul_inv_rev]
  ring

end
end FromAxioms.SpinTwoMode
