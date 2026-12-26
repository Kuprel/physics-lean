import math.EuclideanWordFluxArea
import math.EuclideanWordLattice

/-!
# Wilson's abelian lattice theory is the flux model

Take gauge group U(1) on a spatial circle with one link and one vertex, and write the link
variable as an angle. The temporal link cancels from every plaquette, so Wilson's transfer
kernel between two time slices is his weight of the difference of the two angles. Haar
measure is invariant under rotations, so the Fourier modes of the angle diagonalize the
transfer operator, and its eigenvalues are the Bessel ratios `I_m(β)/I_0(β)`. A Wilson-loop
probe multiplies by `(1 + cos (θ - x))/2`, which moves each Fourier mode up or down by one.

The Fourier series is a unitary map from the flux space onto the square-integrable functions
of the angle. It carries the flux vacuum to Wilson's vacuum, intertwines the two transfer
operators and carries each flux probe to its Wilson-loop partner. This is an exact dictionary
between two independently constructed theories. Their tables agree, so with `n` transfer
steps between probes Wilson's own tables converge to the continuum theory and obey the area
law.
-/
namespace Theory.EuclideanWord.Abelian
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Kernel Flux CyclicDictionary
open scoped InnerProductSpace ComplexConjugate Real

local notation "𝕋" => AddCircle (2 * π)
local notation "μ𝕋" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ## Wilson's kernel in angle variables -/

/-- The defining representation of U(1), as one-by-one matrices. -/
def rep : Circle →* Matrix Unit Unit ℂ where
  toFun z := Matrix.of fun _ _ => (z : ℂ)
  map_one' := by
    ext i j
    cases i; cases j
    simp
  map_mul' z w := by
    ext i j
    cases i; cases j
    simp [Matrix.mul_apply]

/-- U(1) as a gauge group for Wilson's action. -/
def u1Colour : WilsonTransfer.Colour Circle Unit where
  ρ := rep
  cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    show Continuous fun z : Circle => (z : ℂ)
    exact continuous_subtypeVal
  unitary z := by
    ext i j
    cases i; cases j
    have h : ((z⁻¹ : Circle) : ℂ) = conj (z : ℂ) := Circle.coe_inv_eq_conj z
    simpa [rep, Matrix.conjTranspose_apply] using h

theorem trace_eq (z : Circle) : u1Colour.trace z = (z : ℂ).re := by
  rw [WilsonTransfer.Colour.trace, Matrix.trace, Fintype.sum_unique, Fintype.card_unit,
    Nat.cast_one, div_one]
  rfl

/-- The link variable with angle `x`. -/
def link (x : 𝕋) : Unit → Circle := fun _ => AddCircle.toCircle x

theorem link_apply (x : 𝕋) (e : Unit) : link x e = AddCircle.toCircle x := rfl

theorem link_cont : Continuous link := continuous_pi fun _ => AddCircle.continuous_toCircle

/-- Wilson's weight of one plaquette as a function of the angle around it, divided by its
maximum. -/
def weight (β : ℝ) (z : 𝕋) : ℝ := Real.exp (β * ((AddCircle.toCircle z : ℂ).re - 1))

theorem weight_coe (β θ : ℝ) : weight β (θ : 𝕋) = Bessel.w β θ := by
  rw [weight, Bessel.w, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    div_self Real.two_pi_pos.ne', one_mul]

/-- In angle variables Wilson's plaquette weight depends only on the difference of the angles of
the two spatial links. -/
theorem kernel_eq (β : ℝ) (x y : 𝕋) :
    u1Colour.kernel β (link x) (link y) = weight β (y - x) := by
  have e : AddCircle.toCircle x * (AddCircle.toCircle y)⁻¹ = (AddCircle.toCircle (y - x))⁻¹ := by
    rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, mul_inv, inv_inv,
      mul_comm]
  have h : u1Colour.interaction (link x) (link y) = (AddCircle.toCircle (y - x) : ℂ).re := by
    rw [WilsonTransfer.Colour.interaction, Fintype.sum_unique, link_apply, link_apply, trace_eq,
      e, Circle.coe_inv_eq_conj, Complex.conj_re]
  rw [WilsonTransfer.Colour.kernel, h, weight, Fintype.card_unit, Nat.cast_one]
  congr 1
  ring

/-- One transfer step of Wilson's U(1) theory on one link, in angle variables, with Haar
measure on the angle. -/
abbrev wstep (β : ℝ) (hb : 0 ≤ β) : WilsonTransfer.Step 𝕋 where
  μ := μ𝕋
  prob := inferInstance
  K x y := u1Colour.kernel β (link x) (link y)
  cont := u1Colour.kernel_pair β (link_cont.comp continuous_fst) (link_cont.comp continuous_snd)
  δ := Real.exp (-2 * β * Fintype.card Unit)
  pos := Real.exp_pos _
  le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hb) (Nat.cast_nonneg _))
  range x y := u1Colour.bounds hb (link x) (link y)

/-- The transfer kernel is Wilson's weight `exp (β (cos (φ - θ) - 1))`. -/
theorem wstep_K (β : ℝ) (hb : 0 ≤ β) (θ φ : ℝ) :
    (wstep β hb).K (θ : 𝕋) (φ : 𝕋) = Real.exp (β * (Real.cos (φ - θ) - 1)) := by
  show u1Colour.kernel β (link θ) (link φ) = _
  rw [kernel_eq, ← AddCircle.coe_sub, weight_coe, Bessel.w]

section Temporal
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- With one vertex the temporal link cancels from the plaquette, so Wilson's average over it
changes nothing: the kernel above is the transfer kernel of row 7e. -/
theorem transfer_eq (β : ℝ) (hb : 0 ≤ β) (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν]
    (x y : 𝕋) :
    u1Colour.transfer (fun _ : Unit => ()) (fun _ : Unit => ()) ν β (link x) (link y) =
      (wstep β hb).K x y := by
  have h : ∀ v : Unit → Circle,
      WilsonTransfer.gauge (fun _ : Unit => ()) (fun _ : Unit => ()) v (link y) = link y := by
    intro v
    funext e
    simp only [WilsonTransfer.gauge]
    rw [mul_comm (v ()) (link y e), mul_inv_cancel_right]
  have e : ∫ v, u1Colour.kernel β (link x)
      (WilsonTransfer.gauge (fun _ : Unit => ()) (fun _ : Unit => ()) v (link y)) ∂ν =
        u1Colour.kernel β (link x) (link y) := by
    simp only [h, integral_const, probReal_univ, one_smul]
  exact e

end Temporal

theorem wsymm (β : ℝ) (hb : 0 ≤ β) (x y : 𝕋) : (wstep β hb).K x y = (wstep β hb).K y x :=
  u1Colour.symmetric β (link x) (link y)

/-- Reflection positivity, from Wilson's theorem for any compact gauge group. -/
theorem wrp (β : ℝ) (hb : 0 ≤ β) (u : C(𝕋, ℝ)) :
    0 ≤ ∫ x, u x * (wstep β hb).act u x ∂(wstep β hb).μ := by
  have a := u1Colour.reflection μ𝕋 hb link_cont u.continuous
  let F (p : 𝕋 × 𝕋) := u p.1 * u p.2 * u1Colour.kernel β (link p.1) (link p.2)
  have hF : Continuous F := ((u.continuous.comp continuous_fst).mul
    (u.continuous.comp continuous_snd)).mul
      (u1Colour.kernel_pair β (link_cont.comp continuous_fst) (link_cont.comp continuous_snd))
  change 0 ≤ ∫ p, F p ∂(Measure.prod μ𝕋 μ𝕋) at a
  rw [WilsonTransfer.split μ𝕋 μ𝕋 hF] at a
  simp only [F, mul_assoc, mul_comm (u _) (u1Colour.kernel β _ _), integral_const_mul] at a
  exact a

/-! ## The Fourier modes diagonalize the transfer step -/

theorem w_neg (β θ : ℝ) : Bessel.w β (-θ) = Bessel.w β θ := by
  rw [Bessel.w, Bessel.w, Real.cos_neg]

theorem sin_integral (β : ℝ) (m : ℤ) : ∫ θ in (-π)..π, Bessel.w β θ * Real.sin (m * θ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (f := fun θ => Bessel.w β θ * Real.sin (m * θ))
  simp only [neg_neg, w_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at h
  linarith

theorem cos_natAbs (m : ℤ) (θ : ℝ) : Real.cos ((m.natAbs : ℝ) * θ) = Real.cos (m * θ) := by
  have h : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h]
  rcases abs_choice (m : ℝ) with e | e
  · rw [e]
  · rw [e, neg_mul, Real.cos_neg]

theorem integrand (β : ℝ) (m : ℤ) (θ : ℝ) :
    (weight β (θ : 𝕋) : ℂ) * AddCircle.fourier m (θ : 𝕋) =
      ((Bessel.w β θ * Real.cos ((m.natAbs : ℝ) * θ) : ℝ) : ℂ) +
        ((Bessel.w β θ * Real.sin (m * θ) : ℝ) : ℂ) * Complex.I := by
  have e : 2 * (π : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) / ((2 * π : ℝ) : ℂ) =
      ((m * θ : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff (by exact_mod_cast Real.two_pi_pos.ne' : ((2 * π : ℝ) : ℂ) ≠ 0)]
    push_cast
    ring
  rw [weight_coe, AddCircle.fourier_coe_apply, e, Complex.exp_mul_I, cos_natAbs, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast
  ring

/-- The eigenvalue of the Fourier mode `m` is `c β |m|/(2π)`, the Bessel coefficient
`I_m(β) e^{-β}`. -/
theorem eigen_eq (β : ℝ) (m : ℤ) :
    ∫ z, (weight β z : ℂ) * AddCircle.fourier m z ∂μ𝕋 = ((Bessel.c β m.natAbs / (2 * π) : ℝ) : ℂ) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) (-π),
    show -π + 2 * π = π by ring]
  simp_rw [integrand]
  have h1 : IntervalIntegrable
      (fun θ : ℝ => ((Bessel.w β θ * Real.cos ((m.natAbs : ℝ) * θ) : ℝ) : ℂ)) volume (-π) π :=
    (Complex.continuous_ofReal.comp ((Bessel.w_cont β).mul (by fun_prop))).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun θ : ℝ => ((Bessel.w β θ * Real.sin (m * θ) : ℝ) : ℂ) * Complex.I) volume (-π) π :=
    ((Complex.continuous_ofReal.comp ((Bessel.w_cont β).mul (by fun_prop))).mul
      continuous_const).intervalIntegrable _ _
  have hc : ∫ θ in (-π)..π, Bessel.w β θ * Real.cos ((m.natAbs : ℝ) * θ) =
      Bessel.c β m.natAbs := rfl
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hc, sin_integral,
    Complex.real_smul]
  push_cast
  ring

theorem fourier_shift (m : ℤ) (x z : 𝕋) : AddCircle.fourier m (x + z) = AddCircle.fourier m x * AddCircle.fourier m z := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

theorem kfun_fourier (β : ℝ) (hb : 0 ≤ β) (m : ℤ) :
    kfun (wstep β hb) (ℓ[wstep β hb] (AddCircle.fourier m)) =
      ((Bessel.c β m.natAbs / (2 * π) : ℝ) : ℂ) • AddCircle.fourier m := by
  ext x
  rw [kfun_vec, smul_apply, smul_eq_mul]
  change ∫ y, ((wstep β hb).K x y : ℂ) * AddCircle.fourier m y ∂μ𝕋 = _
  have h1 : ∫ y, ((wstep β hb).K x y : ℂ) * AddCircle.fourier m y ∂μ𝕋 =
      ∫ z, ((wstep β hb).K x (x + z) : ℂ) * AddCircle.fourier m (x + z) ∂μ𝕋 :=
    (integral_add_left_eq_self (fun y => ((wstep β hb).K x y : ℂ) * AddCircle.fourier m y) x).symm
  have h2 : ∀ z, ((wstep β hb).K x (x + z) : ℂ) * AddCircle.fourier m (x + z) =
      AddCircle.fourier m x * ((weight β z : ℂ) * AddCircle.fourier m z) := by
    intro z
    have hk : (wstep β hb).K x (x + z) = weight β z := by
      show u1Colour.kernel β (link x) (link (x + z)) = _
      rw [kernel_eq, add_sub_cancel_left]
    rw [hk, fourier_shift]
    ring
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, eigen_eq]
  ring

theorem act_one (β : ℝ) (hb : 0 ≤ β) (x : 𝕋) :
    (wstep β hb).act 1 x = Bessel.c β 0 / (2 * π) * (1 : C(𝕋, ℝ)) x := by
  have e : cplx (1 : C(𝕋, ℝ)) = AddCircle.fourier 0 := by
    ext y
    simp [cplx]
  have h := DFunLike.congr_fun (kfun_real (wstep β hb) 1) x
  rw [e, kfun_fourier, smul_apply, AddCircle.fourier_zero, smul_eq_mul, mul_one,
    Int.natAbs_zero] at h
  have h3 : Bessel.c β 0 / (2 * π) = (wstep β hb).act 1 x := Complex.ofReal_injective h
  rw [one_apply, mul_one]
  exact h3.symm

/-- Haar measure is invariant under rotations, so the constant function is the positive ground
state, with the mean weight as eigenvalue. -/
def wground (β : ℝ) (hb : 0 ≤ β) : Ground (wstep β hb) where
  r := Bessel.c β 0 / (2 * π)
  f := 1
  pos := div_pos (Bessel.c_zero_pos β) Real.two_pi_pos
  fpos _ := by simp
  eigen x := act_one β hb x

/-! ## Wilson-loop probes -/

/-- The Wilson-loop probe `(1 + cos (θ - x))/2`, as a continuous function of `x` and `θ`. -/
def probeMap : C(ℝ × 𝕋, ℝ) :=
  ⟨fun p => (1 + ((AddCircle.toCircle p.2 : ℂ) * phase p.1).re) / 2, by
    have h1 : Continuous fun p : ℝ × 𝕋 => (AddCircle.toCircle p.2 : ℂ) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    have h2 : Continuous fun p : ℝ × 𝕋 => phase p.1 := phase_cont.comp continuous_fst
    exact (continuous_const.add (Complex.continuous_re.comp (h1.mul h2))).div_const 2⟩

def wprobe (x : ℝ) : C(𝕋, ℝ) := probeMap.curry x

theorem wprobe_apply (x : ℝ) (θ : 𝕋) :
    wprobe x θ = (1 + ((AddCircle.toCircle θ : ℂ) * phase x).re) / 2 := rfl

theorem wprobe_cont : Continuous wprobe := probeMap.curry.continuous

theorem wprobe_unit (x : ℝ) (θ : 𝕋) : 0 ≤ wprobe x θ ∧ wprobe x θ ≤ 1 := by
  have h := Complex.abs_re_le_norm ((AddCircle.toCircle θ : ℂ) * phase x)
  rw [norm_mul, Circle.norm_coe, phase_norm, one_mul] at h
  rw [wprobe_apply]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- A probe moves each Fourier mode up or down by one unit. -/
theorem probe_fourier (x : ℝ) (m : ℤ) :
    cplx (wprobe x) * AddCircle.fourier m = (1/2 : ℂ) • AddCircle.fourier m + (phase x / 4) • AddCircle.fourier (m + 1) +
      (conj (phase x) / 4) • AddCircle.fourier (m - 1) := by
  ext θ
  have h1 : AddCircle.fourier (m + 1) θ = AddCircle.fourier m θ * (AddCircle.toCircle θ : ℂ) := by
    rw [AddCircle.fourier_add, AddCircle.fourier_one]
  have h2 : AddCircle.fourier (m - 1) θ = AddCircle.fourier m θ * conj (AddCircle.toCircle θ : ℂ) := by
    rw [sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_neg, AddCircle.fourier_one]
  simp only [mul_apply, add_apply, smul_apply,
    smul_eq_mul, h1, h2]
  change (((1 + ((AddCircle.toCircle θ : ℂ) * phase x).re) / 2 : ℝ) : ℂ) * AddCircle.fourier m θ = _
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj, map_mul]
  push_cast
  ring

/-! ## Wilson's theory as a regulated theory -/

/-- **Wilson's U(1) lattice gauge theory** on a spatial circle with one link, in angle
variables, as a regulated theory of row 7e. -/
def wilson (β : ℝ) (hb : 0 ≤ β) : Data ℝ where
  X := 𝕋
  T := wstep β hb
  g := wground β hb
  symm := wsymm β hb
  rp := wrp β hb
  a := wprobe
  unit := wprobe_unit
  cont := wprobe_cont

/-- Its sample: the normalized transfer step, the constant vacuum and the Wilson-loop probes. -/
def wsample (β : ℝ) (hb : 0 ≤ β) : Sample ℝ (Lp ℂ 2 (wstep β hb).μ) :=
  Kernel.sample (wstep β hb) (wground β hb) (wsymm β hb) (wrp β hb) wprobe wprobe_unit

theorem wilson_table (β : ℝ) (hb : 0 ≤ β) : (wilson β hb).table = (wsample β hb).table := rfl

/-- **The flux form of the transfer matrix, derived.** The normalized transfer step multiplies
the Fourier mode `m` by the Bessel ratio `I_m(β)/I_0(β)`. -/
theorem T_fourier (β : ℝ) (hb : 0 ≤ β) (m : ℤ) :
    (wsample β hb).T (ℓ[wstep β hb] (AddCircle.fourier m)) =
      (Bessel.r β m.natAbs : ℂ) • ℓ[wstep β hb] (AddCircle.fourier m) := by
  change ((Bessel.c β 0 / (2 * π) : ℝ) : ℂ)⁻¹ • op (wstep β hb) (ℓ[wstep β hb] (AddCircle.fourier m)) = _
  rw [op_apply, kfun_fourier, map_smul, smul_smul]
  congr 1
  have e : (Bessel.c β 0 / (2 * π))⁻¹ * (Bessel.c β m.natAbs / (2 * π)) =
      Bessel.r β m.natAbs := by
    rw [Bessel.r, inv_div, div_mul_div_comm, mul_comm (2 * π),
      mul_div_mul_right _ _ Real.two_pi_pos.ne']
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, e]

theorem A_fourier (β : ℝ) (hb : 0 ≤ β) (x : ℝ) (m : ℤ) :
    (wsample β hb).A x (ℓ[wstep β hb] (AddCircle.fourier m)) =
      (1/2 : ℂ) • ℓ[wstep β hb] (AddCircle.fourier m) + (phase x / 4) • ℓ[wstep β hb] (AddCircle.fourier (m + 1)) +
        (conj (phase x) / 4) • ℓ[wstep β hb] (AddCircle.fourier (m - 1)) := by
  change mult (wstep β hb) (wprobe x) (ℓ[wstep β hb] (AddCircle.fourier m)) = _
  rw [mult_vec, probe_fourier, map_add, map_add, map_smul, map_smul, map_smul]

/-! ## The dictionary -/

/-- The Fourier series: a unitary map from the flux space onto the square-integrable functions
of the angle, sending the flux `m` to the mode `e^{imθ}`. -/
def fourierU (β : ℝ) (hb : 0 ≤ β) : L2 ℤ ≃ₗᵢ[ℂ] Lp ℂ 2 (wstep β hb).μ :=
  (AddCircle.fourierBasis (T := 2 * π)).repr.symm

theorem U_single (β : ℝ) (hb : 0 ≤ β) (m : ℤ) (z : ℂ) :
    fourierU β hb (lp.single 2 m z) = z • ℓ[wstep β hb] (AddCircle.fourier m) := by
  have e : (lp.single 2 m z : L2 ℤ) = z • (lp.single 2 m (1 : ℂ) : L2 ℤ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have h : fourierU β hb (lp.single 2 m (1 : ℂ)) = ℓ[wstep β hb] (AddCircle.fourier m) :=
    ((AddCircle.fourierBasis (T := 2 * π)).repr_symm_single m).trans (congrFun AddCircle.coe_fourierBasis m)
  rw [e, map_smul]
  exact congrArg (fun v => z • v) h

theorem U_ket (β : ℝ) (hb : 0 ≤ β) (m : ℤ) :
    fourierU β hb (ket m) = ℓ[wstep β hb] (AddCircle.fourier m) :=
  (U_single β hb m 1).trans (one_smul ℂ _)

/-- Two bounded operators on the flux space that agree on every flux basis vector are equal. -/
theorem ext_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L₁ L₂ : L2 ℤ →L[ℂ] E) (h : ∀ m : ℤ, L₁ (lp.single 2 m 1) = L₂ (lp.single 2 m 1)) :
    L₁ = L₂ := by
  ext f
  have hs : HasSum (fun m => (lp.single 2 m (f m) : L2 ℤ)) f :=
    lp.hasSum_single (by simp) f
  have e : ∀ m, L₁ (lp.single 2 m (f m)) = L₂ (lp.single 2 m (f m)) := by
    intro m
    have : (lp.single 2 m (f m) : L2 ℤ) = f m • (lp.single 2 m (1 : ℂ) : L2 ℤ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]
  have h1 := L₁.hasSum hs
  have h2 := L₂.hasSum hs
  simp only [e] at h1
  exact h1.unique h2

theorem probe_ket' (q : ℂ) (m : ℤ) :
    probe (fun m : ℤ => m + 1) succ_injective q (ket m) =
      (1/2 : ℂ) • ket m + (q / 4) • ket (m + 1) + (conj q / 4) • ket (m - 1) := by
  have h1 : back (fun m : ℤ => m + 1) succ_injective (ket m) = ket (m - 1) := by
    simpa using back_ket (m - 1)
  rw [probe_apply, loop_apply, shift_ket, h1]
  module

/-- The vacua correspond: flux zero is the constant function. -/
theorem U_vac (β : ℝ) (hb : 0 ≤ β) : fourierU β hb (u1 β hb 1).Ω = (wsample β hb).Ω := by
  have e : cplx (1 : C(𝕋, ℝ)) = AddCircle.fourier 0 := by
    ext y
    simp [cplx]
  have hn : ‖ℓ[wstep β hb] (AddCircle.fourier 0)‖ = 1 := (AddCircle.orthonormal_fourier (T := 2 * π)).1 0
  change fourierU β hb (lp.single 2 0 1) =
    ((‖ℓ[wstep β hb] (cplx 1)‖ : ℂ)⁻¹) • ℓ[wstep β hb] (cplx 1)
  rw [e, hn, U_single, Complex.ofReal_one, inv_one]

/-- The transfer operators correspond. -/
theorem U_T (β : ℝ) (hb : 0 ≤ β) (v : L2 ℤ) :
    fourierU β hb ((u1 β hb 1).T v) = (wsample β hb).T (fourierU β hb v) := by
  have h := ext_single ((fourierU β hb).toLinearIsometry.toContinuousLinearMap.comp (u1 β hb 1).T)
    ((wsample β hb).T.comp (fourierU β hb).toLinearIsometry.toContinuousLinearMap) (fun m => by
      have hT : (u1 β hb 1).T (lp.single 2 m 1) =
          ((Bessel.r β m.natAbs ^ 1 : ℝ) : ℂ) • lp.single 2 m 1 :=
        diag_single (fun m : ℤ => Bessel.r β m.natAbs ^ 1) (fun i => abs_le_one
          (pow_nonneg (Bessel.r_nonneg hb _) 1) (pow_le_one₀ (Bessel.r_nonneg hb _)
            (Bessel.r_le β _))) m 1
      show fourierU β hb ((u1 β hb 1).T (lp.single 2 m 1)) =
        (wsample β hb).T (fourierU β hb (lp.single 2 m 1))
      rw [hT, map_smul, U_single, one_smul, T_fourier, pow_one])
  exact DFunLike.congr_fun h v

/-- Each flux probe corresponds to its Wilson-loop partner. -/
theorem U_A (β : ℝ) (hb : 0 ≤ β) (x : ℝ) (v : L2 ℤ) :
    fourierU β hb ((u1 β hb 1).A x v) = (wsample β hb).A x (fourierU β hb v) := by
  have h := ext_single
    ((fourierU β hb).toLinearIsometry.toContinuousLinearMap.comp ((u1 β hb 1).A x))
    (((wsample β hb).A x).comp (fourierU β hb).toLinearIsometry.toContinuousLinearMap) (fun m => by
      have hA : (u1 β hb 1).A x (lp.single 2 m 1) = (1/2 : ℂ) • ket m +
          (phase x / 4) • ket (m + 1) + (conj (phase x) / 4) • ket (m - 1) :=
        probe_ket' (phase x) m
      show fourierU β hb ((u1 β hb 1).A x (lp.single 2 m 1)) =
        (wsample β hb).A x (fourierU β hb (lp.single 2 m 1))
      rw [hA, U_single, one_smul, A_fourier, map_add, map_add, map_smul, map_smul, map_smul,
        U_ket, U_ket, U_ket])
  exact DFunLike.congr_fun h v

/-- **An exact dictionary.** The Fourier series carries the flux vacuum to Wilson's vacuum and
intertwines every letter of the two theories. -/
theorem dictionary (β : ℝ) (hb : 0 ≤ β) :
    Dictionary (u1 β hb 1).letters (wsample β hb).letters (u1 β hb 1).Ω (wsample β hb).Ω
      (fourierU β hb) := by
  refine ⟨U_vac β hb, fun a v => ?_⟩
  cases a with
  | none => exact U_T β hb v
  | some x =>
    show fourierU β hb ((u1 β hb 1).T ((u1 β hb 1).A x ((u1 β hb 1).T v))) =
      (wsample β hb).T ((wsample β hb).A x ((wsample β hb).T (fourierU β hb v)))
    rw [U_T, U_A, U_T]

/-- Wilson's theory and the flux model with one transfer step per letter have the same
tables. -/
theorem tables_agree (β : ℝ) (hb : 0 ≤ β) (v : List (Symbol ℝ)) :
    (wilson β hb).table v = (u1 β hb 1).table v :=
  ((dictionary β hb).responses v).symm

/-! ## Several transfer steps per letter -/

section Spread
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A letter of a theory with `n` transfer steps per letter, spelled with single steps. -/
def block (n : ℕ) : Symbol X → List (Symbol X)
  | none => List.replicate n none
  | some i => List.replicate (n - 1) none ++ some i :: List.replicate (n - 1) none

/-- A word of a theory with `n` transfer steps per letter, spelled with single steps. -/
def spread (n : ℕ) : List (Symbol X) → List (Symbol X)
  | [] => []
  | a :: w => block n a ++ spread n w

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem word_append {I : Type*} (A : I → H → H) (Ω : H) (u v : List I) :
    word A Ω (u ++ v) = word A (word A Ω v) u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, word, word, ih]

theorem word_replicate (M : Sample X H) (n : ℕ) (v : H) :
    word M.letters v (List.replicate n none) = (⇑M.T)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, word, ih, Function.iterate_succ_apply']
    rfl

theorem word_block_some (M : Sample X H) {n : ℕ} (hn : 1 ≤ n) (i : X) (v : H) :
    word M.letters v (block n (some i)) = (⇑M.T)^[n] (M.A i ((⇑M.T)^[n] v)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [block, Nat.add_sub_cancel, word_append, word_replicate, word, word_replicate,
    Function.iterate_succ_apply, Function.iterate_succ_apply']
  rfl

theorem word_spread (M M' : Sample X H) {n : ℕ} (hn : 1 ≤ n) (hT : ∀ v, M'.T v = (⇑M.T)^[n] v)
    (hΩ : M'.Ω = M.Ω) (hA : ∀ i v, M'.A i v = M.A i v) (w : List (Symbol X)) :
    word M.letters M.Ω (spread n w) = word M'.letters M'.Ω w := by
  induction w with
  | nil => exact hΩ.symm
  | cons a w ih =>
    rw [spread, word_append, ih]
    cases a with
    | none =>
      rw [block, word_replicate]
      exact (hT _).symm
    | some i =>
      rw [word_block_some M hn]
      show _ = M'.T (M'.A i (M'.T (word M'.letters M'.Ω w)))
      rw [hT, hA, hT]

/-- A theory whose transfer step is the `n`-th power of another's, with the same vacuum and
probes, has the tables of the other at the spread words. -/
theorem table_spread (M M' : Sample X H) {n : ℕ} (hn : 1 ≤ n)
    (hT : ∀ v, M'.T v = (⇑M.T)^[n] v) (hΩ : M'.Ω = M.Ω) (hA : ∀ i v, M'.A i v = M.A i v)
    (w : List (Symbol X)) : M.table (spread n w) = M'.table w := by
  change ⟪M.Ω, word M.letters M.Ω (spread n w)⟫_ℂ = ⟪M'.Ω, word M'.letters M'.Ω w⟫_ℂ
  rw [word_spread M M' hn hT hΩ hA, hΩ]

end Spread

theorem u1_iterate_apply (β : ℝ) (hb : 0 ≤ β) (n : ℕ) (v : L2 ℤ) (k : ℤ) :
    ((⇑(u1 β hb 1).T)^[n] v) k = ((Bessel.r β k.natAbs ^ n : ℝ) : ℂ) * v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((Bessel.r β k.natAbs ^ 1 : ℝ) : ℂ) * ((⇑(u1 β hb 1).T)^[n] v) k = _
    rw [ih]
    push_cast
    ring

theorem u1_iterate (β : ℝ) (hb : 0 ≤ β) (n : ℕ) (v : L2 ℤ) :
    (u1 β hb n).T v = (⇑(u1 β hb 1).T)^[n] v := by
  refine lp.ext (funext fun k => ?_)
  rw [u1_iterate_apply]
  rfl

theorem u1_spread (β : ℝ) (hb : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (u1 β hb 1).table (spread n w) = (u1 β hb n).table w :=
  table_spread (u1 β hb 1) (u1 β hb n) hn (u1_iterate β hb n) rfl (fun _ _ => rfl) w

/-- With `n` transfer steps between letters, Wilson's tables are those of the flux model with
transfer factors `r β |m| ^ n`. -/
theorem wilson_spread (β : ℝ) (hb : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (wilson β hb).table (spread n w) = (u1 β hb n).table w := by
  rw [tables_agree, u1_spread β hb hn]

/-- **Continuum limit of Wilson's abelian theory.** If `β → ∞` and the number `n` of transfer
steps per letter satisfies `n/β → τ`, Wilson's tables converge to the continuum theory. -/
theorem wilson_tendsto {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 ≤ τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (w : List (Symbol ℝ)) :
    Tendsto (fun k => (wilson (β k) (hβ0 k)).table (spread (n k) w)) l
      (𝓝 ((u1Limit τ hτ).table w)) := by
  have e : (fun k => (wilson (β k) (hβ0 k)).table (spread (n k) w)) =
      fun k => (u1 (β k) (hβ0 k) (n k)).table w :=
    funext fun k => wilson_spread (β k) (hβ0 k) (hn1 k) w
  rw [e]
  exact u1_tendsto hβ0 hτ hβ hn w

/-- **Wilson's theory obeys the area law.** Two Wilson-loop probes `2n` transfer steps apart
have the continuum correlation `1/4 + e^{-τ} cos (x - y)/8`. -/
theorem wilson_area {ι : Type*} {l : Filter ι} {β : ι → ℝ} {n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 ≤ τ) (hβ : Tendsto β l atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) l (𝓝 τ)) (x y : ℝ) :
    Tendsto (fun k => (wilson (β k) (hβ0 k)).table (spread (n k) [some y, some x])) l
      (𝓝 ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ)) := by
  rw [← u1Limit_pair τ hτ x y]
  exact wilson_tendsto hβ0 hn1 hτ hβ hn _

end
end Theory.EuclideanWord.Abelian
