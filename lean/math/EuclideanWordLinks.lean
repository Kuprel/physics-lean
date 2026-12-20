import math.EuclideanWordAbelian

/-!
# Wilson's abelian theory on a spatial circle of several links

Take gauge group U(1) on a spatial circle with `L` links and `L` vertices. Row 7e integrates the
temporal links, so its transfer kernel averages Wilson's plaquette weights over the temporal
gauge transformations, and it uses Haar measure on the spatial links. The holonomy, the product
of the link variables around the circle, is unchanged by gauge transformations. For each fixed
temporal configuration the average of a holonomy mode over the spatial links therefore loses
the temporal links, and what remains factors into one average for each link. Each holonomy mode
`y ↦ hol y ^ m` is an eigenfunction of Wilson's transfer operator, with normalized eigenvalue
`(I_m(β)/I_0(β)) ^ L`. A Wilson loop around the circle moves the mode up or down by one.

The holonomy modes are orthonormal, so they give an isometry from the flux space into the
square-integrable functions of the links. It carries the flux vacuum to
Wilson's vacuum, built in row 7e from its own Perron ground state. It intertwines the transfer
operators and carries each flux probe to its Wilson-loop partner. The tables of Wilson's theory
are therefore those of the flux model with transfer factors `r β |m| ^ L`. With `n` transfer
steps per letter they converge to the continuum theory when `L n/β → τ`. On a circle of fixed
length with lattice spacing going to zero this is the scaling `τ = g² × area`.
-/

namespace Theory.EuclideanWord.Links
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Kernel Flux CyclicDictionary
open scoped InnerProductSpace ComplexConjugate Real

local notation "𝕋" => AddCircle (2 * π)
local notation "μ𝕋" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

/-- Borel sets of the circle group. -/
scoped instance : MeasurableSpace Circle := borel Circle
scoped instance : BorelSpace Circle := ⟨rfl⟩

/-! ## Haar measure on the links -/

theorem toCircle_surj (z : Circle) : ∃ a : 𝕋, AddCircle.toCircle a = z :=
  ⟨(AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z, by
    rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]⟩

theorem toCircle_meas : Measurable (AddCircle.toCircle : 𝕋 → Circle) :=
  AddCircle.continuous_toCircle.measurable

/-- Haar measure on U(1), the image of the normalized measure on angles. -/
def haarC : Measure Circle := Measure.map AddCircle.toCircle μ𝕋

instance : IsProbabilityMeasure haarC :=
  Measure.isProbabilityMeasure_map toCircle_meas.aemeasurable

instance : haarC.IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  obtain ⟨a, rfl⟩ := toCircle_surj g
  have e : (fun z => AddCircle.toCircle a * z) ∘ AddCircle.toCircle =
      AddCircle.toCircle ∘ (fun x : 𝕋 => a + x) := by
    funext x
    simp only [Function.comp_apply, AddCircle.toCircle_add]
  rw [haarC, Measure.map_map (measurable_const_mul _) toCircle_meas, e,
    ← Measure.map_map toCircle_meas (measurable_const_add a), map_add_left_eq_self]

theorem haarC_integral (f : Circle → ℂ) (hf : Continuous f) :
    ∫ z, f z ∂haarC = ∫ θ, f (AddCircle.toCircle θ) ∂μ𝕋 :=
  integral_map toCircle_meas.aemeasurable hf.aestronglyMeasurable

/-- The mean of `z ^ k` over the circle group. -/
theorem haarC_zpow (k : ℤ) : ∫ z, ((z ^ k : Circle) : ℂ) ∂haarC = if k = 0 then 1 else 0 := by
  rw [haarC_integral (fun z => ((z ^ k : Circle) : ℂ))
    (continuous_subtype_val.comp (continuous_zpow k))]
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * π)) 0 k
  rw [ContinuousMap.inner_toLp μ𝕋 (fourier 0) (fourier k)] at h
  simp only [fourier_zero, map_one, mul_one] at h
  simp_rw [← AddCircle.toCircle_zsmul, ← fourier_apply]
  rw [h]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg (Ne.symm hk), if_neg hk]

variable (L : ℕ)

/-- Haar measure on the spatial links. -/
abbrev links : Measure (Fin L → Circle) := Measure.pi fun _ => haarC

theorem links_prod (f : Fin L → Circle → ℂ) :
    ∫ y, ∏ e, f e (y e) ∂links L = ∏ e, ∫ z, f e z ∂haarC :=
  integral_fintype_prod_eq_prod f

/-! ## The holonomy -/

/-- The holonomy: the product of the link variables around the spatial circle. -/
def hol (y : Fin L → Circle) : Circle := ∏ e, y e

theorem hol_cont : Continuous (hol L) :=
  continuous_finsetProd _ fun e _ => continuous_apply e

/-- Link `e` runs from vertex `e` to vertex `e + 1`. -/
abbrev tgt : Fin L → Fin L := ⇑(finRotate L)

/-- A temporal gauge transformation multiplies each link by a fixed element. -/
def shiftOf (v : Fin L → Circle) : Fin L → Circle := fun e => v e * (v (tgt L e))⁻¹

theorem gauge_mul (v y : Fin L → Circle) :
    WilsonTransfer.gauge id (tgt L) v y = shiftOf L v * y := by
  funext e
  simp only [WilsonTransfer.gauge, id_eq, shiftOf, Pi.mul_apply]
  rw [mul_right_comm]

/-- The holonomy is gauge invariant: every vertex is the source of one link and the target of
another. -/
theorem hol_gauge (v y : Fin L → Circle) :
    hol L (WilsonTransfer.gauge id (tgt L) v y) = hol L y := by
  have h : ∏ e, v (finRotate L e) = ∏ e, v e := Equiv.prod_comp (finRotate L) v
  simp only [hol, WilsonTransfer.gauge, id_eq, tgt, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, h]
  rw [mul_comm (∏ e, v e) (∏ e, y e), mul_inv_cancel_right]

/-- The holonomy mode `y ↦ hol y ^ m`, the wave function of flux `m`. -/
def mode (m : ℤ) : C(Fin L → Circle, ℂ) :=
  ⟨fun y => ((hol L y ^ m : Circle) : ℂ), continuous_subtype_val.comp ((hol_cont L).zpow m)⟩

theorem mode_apply (m : ℤ) (y : Fin L → Circle) : mode L m y = ((hol L y ^ m : Circle) : ℂ) :=
  rfl

theorem circle_coe_prod (f : Fin L → Circle) : ((∏ e, f e : Circle) : ℂ) = ∏ e, (f e : ℂ) :=
  map_prod Circle.coeHom f Finset.univ

theorem mode_prod (m : ℤ) (y : Fin L → Circle) :
    mode L m y = ∏ e, ((y e ^ m : Circle) : ℂ) := by
  rw [mode_apply, hol, ← Finset.prod_zpow, circle_coe_prod]

theorem mode_succ (m : ℤ) (y : Fin L → Circle) :
    mode L (m + 1) y = mode L m y * (hol L y : ℂ) := by
  rw [mode_apply, mode_apply, zpow_add_one, Circle.coe_mul]

theorem mode_pred (m : ℤ) (y : Fin L → Circle) :
    mode L (m - 1) y = mode L m y * conj (hol L y : ℂ) := by
  rw [mode_apply, mode_apply, zpow_sub_one, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem conj_mode_mul (m n : ℤ) (y : Fin L → Circle) :
    conj (mode L m y) * mode L n y = mode L (n - m) y := by
  rw [mode_apply, mode_apply, mode_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← zpow_neg,
    ← zpow_add, neg_add_eq_sub]

theorem mode_gauge (m : ℤ) (v y : Fin L → Circle) :
    mode L m (WilsonTransfer.gauge id (tgt L) v y) = mode L m y := by
  rw [mode_apply, mode_apply, hol_gauge]

/-- With at least one link the holonomy modes average to zero, except the constant mode. -/
theorem mode_integral (hL : 0 < L) (k : ℤ) :
    ∫ y, mode L k y ∂links L = if k = 0 then 1 else 0 := by
  simp_rw [mode_prod]
  rw [links_prod L (fun _ z => ((z ^ k : Circle) : ℂ)), Finset.prod_const, haarC_zpow,
    Finset.card_univ, Fintype.card_fin]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, zero_pow hL.ne']

/-! ## Wilson's kernel factors over the links -/

/-- Wilson's weight of one plaquette with holonomy `z`, divided by its maximum. -/
def wt (β : ℝ) (z : Circle) : ℝ := Real.exp (β * ((z : ℂ).re - 1))

theorem wt_cont (β : ℝ) : Continuous (wt β) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((Complex.continuous_re.comp continuous_subtype_val).sub continuous_const))

theorem wt_inv (β : ℝ) (z : Circle) : wt β z⁻¹ = wt β z := by
  rw [wt, wt, Circle.coe_inv_eq_conj, Complex.conj_re]

/-- Wilson's kernel between two time slices, in temporal gauge, is the product of the plaquette
weights. -/
theorem kernel_prod (β : ℝ) (x y : Fin L → Circle) :
    Abelian.u1Colour.kernel β x y = ∏ e, wt β (x e * (y e)⁻¹) := by
  unfold wt
  rw [WilsonTransfer.Colour.kernel, WilsonTransfer.Colour.interaction, ← Real.exp_sum]
  congr 1
  simp only [Abelian.trace_eq, Fintype.card_fin, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.mul_sum, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- The weight of one link against a power of its upper variable: the Bessel coefficient. -/
theorem site (β : ℝ) (m : ℤ) (a : Circle) :
    ∫ z, (wt β (a * z⁻¹) : ℂ) * ((z ^ m : Circle) : ℂ) ∂haarC =
      ((a ^ m : Circle) : ℂ) * ((Bessel.c β m.natAbs / (2 * π) : ℝ) : ℂ) := by
  rw [← integral_mul_left_eq_self _ a]
  have h1 : ∀ z : Circle, (wt β (a * (a * z)⁻¹) : ℂ) * (((a * z) ^ m : Circle) : ℂ) =
      ((a ^ m : Circle) : ℂ) * ((wt β z : ℂ) * ((z ^ m : Circle) : ℂ)) := by
    intro z
    rw [mul_inv, mul_inv_cancel_left, wt_inv, mul_zpow, Circle.coe_mul]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  rw [haarC_integral (fun z => (wt β z : ℂ) * ((z ^ m : Circle) : ℂ))
    ((Complex.continuous_ofReal.comp (wt_cont β)).mul
      (continuous_subtype_val.comp (continuous_zpow m)))]
  have h2 : ∀ θ : 𝕋, (wt β (AddCircle.toCircle θ) : ℂ) *
      ((AddCircle.toCircle θ ^ m : Circle) : ℂ) = (Abelian.weight β θ : ℂ) * fourier m θ := by
    intro θ
    rw [fourier_apply, AddCircle.toCircle_zsmul]
    rfl
  simp_rw [h2]
  exact Abelian.eigen_eq β m

/-- Without temporal links each holonomy mode is an eigenfunction of the kernel: the link
averages factor. -/
theorem free_mode (β : ℝ) (m : ℤ) (x : Fin L → Circle) :
    ∫ y, (Abelian.u1Colour.kernel β x y : ℂ) * mode L m y ∂links L =
      (((Bessel.c β m.natAbs / (2 * π)) ^ L : ℝ) : ℂ) * mode L m x := by
  have h : ∀ y : Fin L → Circle, (Abelian.u1Colour.kernel β x y : ℂ) * mode L m y =
      ∏ e, ((wt β (x e * (y e)⁻¹) : ℂ) * ((y e ^ m : Circle) : ℂ)) := by
    intro y
    rw [kernel_prod, mode_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [links_prod L (fun e z => (wt β (x e * z⁻¹) : ℂ) * ((z ^ m : Circle) : ℂ))]
  simp_rw [site]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mode_prod,
    Complex.ofReal_pow]
  ring

/-- The integrand of the transfer operator on a holonomy mode, at fixed temporal links. -/
def gint (β : ℝ) (m : ℤ) (x y v : Fin L → Circle) : ℂ :=
  (Abelian.u1Colour.kernel β x (WilsonTransfer.gauge id (tgt L) v y) : ℂ) * mode L m y

section Transfer
variable (ν : Measure (Fin L → Circle)) [IsProbabilityMeasure ν]

/-- **The temporal links drop out.** For any law of the temporal gauge transformations, Wilson's
transfer kernel acts on the holonomy mode `m` by the `L`-th power of the Bessel coefficient. -/
theorem transfer_mode (β : ℝ) (m : ℤ) (x : Fin L → Circle) :
    ∫ y, (Abelian.u1Colour.transfer id (tgt L) ν β x y : ℂ) * mode L m y ∂links L =
      (((Bessel.c β m.natAbs / (2 * π)) ^ L : ℝ) : ℂ) * mode L m x := by
  have hc : Continuous (Function.uncurry (gint L β m x)) := by
    have h1 := Abelian.u1Colour.link_cont id (tgt L) β
      (X := (Fin L → Circle) × (Fin L → Circle)) (fun _ => x) Prod.fst Prod.snd
      continuous_const continuous_fst continuous_snd
    exact (Complex.continuous_ofReal.comp h1).mul ((mode L m).continuous.comp continuous_fst)
  have hi : Integrable (Function.uncurry (gint L β m x)) ((links L).prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ y, (Abelian.u1Colour.transfer id (tgt L) ν β x y : ℂ) * mode L m y =
      ∫ v, gint L β m x y v ∂ν := by
    intro y
    show _ = ∫ v, (Abelian.u1Colour.kernel β x (WilsonTransfer.gauge id (tgt L) v y) : ℂ) *
      mode L m y ∂ν
    rw [WilsonTransfer.Colour.transfer, ← integral_complex_ofReal, ← integral_mul_const]
  have h2 : ∀ v, ∫ y, gint L β m x y v ∂links L =
      (((Bessel.c β m.natAbs / (2 * π)) ^ L : ℝ) : ℂ) * mode L m x := by
    intro v
    have e : ∀ y, gint L β m x y v = (Abelian.u1Colour.kernel β x (shiftOf L v * y) : ℂ) *
        mode L m (shiftOf L v * y) := by
      intro y
      rw [gint, ← gauge_mul, mode_gauge]
    simp_rw [e]
    rw [integral_mul_left_eq_self
      (fun y => (Abelian.u1Colour.kernel β x y : ℂ) * mode L m y) (shiftOf L v), free_mode]
  simp_rw [h1]
  rw [integral_integral_swap hi]
  simp_rw [h2]
  simp only [integral_const, probReal_univ, one_smul]

end Transfer

/-! ## Wilson-loop probes -/

/-- The Wilson-loop probe `(1 + cos (Θ - x))/2` of the holonomy `e^{iΘ}`, as a continuous
function of `x` and the links. -/
def wloopMap : C(ℝ × (Fin L → Circle), ℝ) :=
  ⟨fun p => (1 + ((hol L p.2 : ℂ) * phase p.1).re) / 2, by
    have h1 : Continuous fun p : ℝ × (Fin L → Circle) => (hol L p.2 : ℂ) :=
      continuous_subtype_val.comp ((hol_cont L).comp continuous_snd)
    have h2 : Continuous fun p : ℝ × (Fin L → Circle) => phase p.1 :=
      phase_cont.comp continuous_fst
    exact (continuous_const.add (Complex.continuous_re.comp (h1.mul h2))).div_const 2⟩

def wloop (x : ℝ) : C(Fin L → Circle, ℝ) := (wloopMap L).curry x

theorem wloop_apply (x : ℝ) (y : Fin L → Circle) :
    wloop L x y = (1 + ((hol L y : ℂ) * phase x).re) / 2 := rfl

theorem wloop_cont : Continuous (wloop L) := (wloopMap L).curry.continuous

theorem wloop_unit (x : ℝ) (y : Fin L → Circle) : 0 ≤ wloop L x y ∧ wloop L x y ≤ 1 := by
  have h := Complex.abs_re_le_norm ((hol L y : ℂ) * phase x)
  rw [norm_mul, Circle.norm_coe, phase_norm, one_mul] at h
  rw [wloop_apply]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- A Wilson loop moves each holonomy mode up or down by one unit. -/
theorem wloop_mode (x : ℝ) (m : ℤ) :
    cplx (wloop L x) * mode L m = (1/2 : ℂ) • mode L m + (phase x / 4) • mode L (m + 1) +
      (conj (phase x) / 4) • mode L (m - 1) := by
  ext y
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mode_succ, mode_pred]
  change (((1 + ((hol L y : ℂ) * phase x).re) / 2 : ℝ) : ℂ) * mode L m y = _
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.re_eq_add_conj, map_mul]
  push_cast
  ring

/-! ## The ground state does not depend on the choice made in row 7e -/

section Unique
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (T : WilsonTransfer.Step X)

theorem ground_prop (g h : Ground T) (hp : ∃ c : ℝ, ∀ x, g.f x = c * h.f x) (z : X) :
    g.r = h.r ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, g.f x = c * h.f x := by
  obtain ⟨c, hc⟩ := hp
  have hc0 : 0 < c := by
    have h1 := g.fpos z
    rw [hc z] at h1
    nlinarith [h.fpos z]
  refine ⟨?_, c, hc0, hc⟩
  have hf : g.f = c • h.f := by
    ext x
    rw [hc x, ContinuousMap.smul_apply, smul_eq_mul]
  have e1 := g.eigen z
  rw [hf, T.rescale, h.eigen, ContinuousMap.smul_apply, smul_eq_mul] at e1
  have hz : c * h.f z ≠ 0 := (mul_pos hc0 (h.fpos z)).ne'
  apply mul_right_cancel₀ hz
  linear_combination -e1

/-- Two positive ground states of one transfer step have the same eigenvalue and are positive
multiples of each other. -/
theorem ground_eq (g h : Ground T) (z : X) :
    g.r = h.r ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, g.f x = c * h.f x := by
  rcases T.separate h.pos h.fpos h.eigen z g.eigen with hp | b1
  · exact ground_prop T g h hp z
  rcases T.separate g.pos g.fpos g.eigen z h.eigen with hp | b2
  · exfalso
    obtain ⟨e, -⟩ := ground_prop T h g hp z
    rw [abs_of_pos g.pos, ← e] at b1
    nlinarith [mul_pos T.pos h.pos]
  · exfalso
    rw [abs_of_pos g.pos] at b1
    rw [abs_of_pos h.pos] at b2
    have hd0 : 0 ≤ 1 - T.δ := sub_nonneg.mpr T.le
    have b3 := mul_le_mul_of_nonneg_left b2 hd0
    have b4 : (1 - T.δ) * g.r ≤ g.r := by nlinarith [g.pos, T.pos]
    have b5 := mul_le_mul_of_nonneg_left b4 hd0
    linarith [mul_pos T.pos g.pos]

end Unique

/-! ## Wilson's theory on the circle of links -/

section Wilson
variable (ν : Measure (Fin L → Circle)) [IsProbabilityMeasure ν] {β : ℝ} (hb : 0 ≤ β)

/-- One transfer step of Wilson's U(1) theory on the circle of `L` links: the slice of row 7e. -/
abbrev slice : WilsonTransfer.Step (Fin L → Circle) :=
  Abelian.u1Colour.slice id (tgt L) ν (links L) hb

theorem slice_μ : (slice L ν hb).μ = links L := rfl

theorem kfun_mode (m : ℤ) :
    kfun (slice L ν hb) (ℓ[slice L ν hb] (mode L m)) =
      (((Bessel.c β m.natAbs / (2 * π)) ^ L : ℝ) : ℂ) • mode L m := by
  ext x
  rw [kfun_vec, ContinuousMap.smul_apply, smul_eq_mul]
  exact transfer_mode L ν β m x

theorem act_one (x : Fin L → Circle) :
    (slice L ν hb).act 1 x = (Bessel.c β 0 / (2 * π)) ^ L * (1 : C(Fin L → Circle, ℝ)) x := by
  have e : cplx (1 : C(Fin L → Circle, ℝ)) = mode L 0 := by
    ext y
    simp [cplx, mode_apply]
  have h := DFunLike.congr_fun (kfun_real (slice L ν hb) 1) x
  rw [e, kfun_mode, ContinuousMap.smul_apply, smul_eq_mul, Int.natAbs_zero, mode_apply,
    zpow_zero, Circle.coe_one, mul_one] at h
  have h3 : (Bessel.c β 0 / (2 * π)) ^ L = (slice L ν hb).act 1 x := Complex.ofReal_injective h
  rw [ContinuousMap.one_apply, mul_one]
  exact h3.symm

/-- The constant function is a positive ground state, with eigenvalue the `L`-th power of the
mean weight. -/
def rground : Ground (slice L ν hb) where
  r := (Bessel.c β 0 / (2 * π)) ^ L
  f := 1
  pos := pow_pos (div_pos (Bessel.c_zero_pos β) Real.two_pi_pos) L
  fpos _ := by simp
  eigen x := act_one L ν hb x

/-- The Perron ground state that row 7e chooses for Wilson's theory. -/
def gW : Ground (slice L ν hb) :=
  Classical.choice (Kernel.wilson_ground id (tgt L) Abelian.u1Colour ν (links L) hb)

/-- Every positive ground state is constant, so the choice made in row 7e is the constant
function up to a positive factor. -/
theorem ground_const (g : Ground (slice L ν hb)) :
    g.r = (Bessel.c β 0 / (2 * π)) ^ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, g.f x = c := by
  obtain ⟨e, c, hc, hf⟩ := ground_eq (slice L ν hb) g (rground L ν hb) (fun _ => 1)
  exact ⟨e, c, hc, fun x => by simpa [rground] using hf x⟩

theorem mode_orthonormal (hL : 0 < L) :
    Orthonormal ℂ (fun m : ℤ => ℓ[slice L ν hb] (mode L m)) := by
  rw [orthonormal_iff_ite]
  intro m n
  show ⟪ℓ[slice L ν hb] (mode L m), ℓ[slice L ν hb] (mode L n)⟫_ℂ = if m = n then 1 else 0
  rw [inner_vec, slice_μ]
  simp_rw [conj_mode_mul]
  rw [mode_integral L hL]
  by_cases h : m = n
  · subst h
    simp
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm h)), if_neg h]

/-- The holonomy modes: an isometry from the flux space into the square-integrable functions of
the links, sending the flux `m` to the mode `hol ^ m`. -/
def holU (hL : 0 < L) : L2 ℤ →ₗᵢ[ℂ] Lp ℂ 2 (slice L ν hb).μ :=
  (mode_orthonormal L ν hb hL).orthogonalFamily.linearIsometry

theorem holU_single (hL : 0 < L) (m : ℤ) (z : ℂ) :
    holU L ν hb hL (lp.single 2 m z) = z • ℓ[slice L ν hb] (mode L m) := by
  rw [holU, OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply]

theorem holU_ket (hL : 0 < L) (m : ℤ) : holU L ν hb hL (ket m) = ℓ[slice L ν hb] (mode L m) :=
  (holU_single L ν hb hL m 1).trans (one_smul ℂ _)

variable [ν.IsMulLeftInvariant]

/-- **Wilson's U(1) lattice gauge theory** on a spatial circle of `L` links: the regulated
theory of row 7e, with Haar measure on the spatial links and Wilson-loop probes. -/
def lattice : Data ℝ :=
  Kernel.wilson id (tgt L) Abelian.u1Colour ν (links L) hb (wloop L) (wloop_unit L) (wloop_cont L)

/-- Its sample, with the ground state chosen in row 7e. -/
def csample : Sample ℝ (Lp ℂ 2 (slice L ν hb).μ) :=
  Kernel.sample (slice L ν hb) (gW L ν hb) (Abelian.u1Colour.transfer_symmetric id (tgt L) ν β)
    (Abelian.u1Colour.form_nonneg id (tgt L) ν (links L) hb) (wloop L) (wloop_unit L)

theorem lattice_table : (lattice L ν hb).table = (csample L ν hb).table := rfl

/-- **The flux form of the transfer matrix, derived on `L` links.** The normalized transfer
step multiplies the holonomy mode `m` by `(I_m(β)/I_0(β)) ^ L`. -/
theorem T_mode (m : ℤ) :
    (csample L ν hb).T (ℓ[slice L ν hb] (mode L m)) =
      ((Bessel.r β m.natAbs ^ L : ℝ) : ℂ) • ℓ[slice L ν hb] (mode L m) := by
  obtain ⟨e, -⟩ := ground_const L ν hb (gW L ν hb)
  change (((gW L ν hb).r : ℂ)⁻¹) • op (slice L ν hb) (ℓ[slice L ν hb] (mode L m)) = _
  rw [e, op_apply, kfun_mode, map_smul, smul_smul]
  congr 1
  have e2 : ((Bessel.c β 0 / (2 * π)) ^ L)⁻¹ * (Bessel.c β m.natAbs / (2 * π)) ^ L =
      Bessel.r β m.natAbs ^ L := by
    rw [← inv_pow, ← mul_pow]
    congr 1
    rw [Bessel.r, inv_div, div_mul_div_comm, mul_comm (2 * π),
      mul_div_mul_right _ _ Real.two_pi_pos.ne']
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, e2]

theorem A_mode (x : ℝ) (m : ℤ) :
    (csample L ν hb).A x (ℓ[slice L ν hb] (mode L m)) =
      (1/2 : ℂ) • ℓ[slice L ν hb] (mode L m) + (phase x / 4) • ℓ[slice L ν hb] (mode L (m + 1)) +
        (conj (phase x) / 4) • ℓ[slice L ν hb] (mode L (m - 1)) := by
  change mult (slice L ν hb) (wloop L x) (ℓ[slice L ν hb] (mode L m)) = _
  rw [mult_vec, wloop_mode, map_add, map_add, map_smul, map_smul, map_smul]

/-- The vacua correspond: flux zero is the constant function, Wilson's vacuum. -/
theorem U_vac (hL : 0 < L) : holU L ν hb hL (u1 β hb L).Ω = (csample L ν hb).Ω := by
  obtain ⟨-, c, hc, hf⟩ := ground_const L ν hb (gW L ν hb)
  have e : cplx (gW L ν hb).f = (c : ℂ) • mode L 0 := by
    ext y
    simp [cplx, hf y, mode_apply]
  have hn : ‖ℓ[slice L ν hb] (mode L 0)‖ = 1 := (mode_orthonormal L ν hb hL).1 0
  change holU L ν hb hL (lp.single 2 0 1) =
    ((‖ℓ[slice L ν hb] (cplx (gW L ν hb).f)‖ : ℂ)⁻¹) • ℓ[slice L ν hb] (cplx (gW L ν hb).f)
  rw [e, map_smul, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le,
    holU_single, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]

/-- The transfer operators correspond. -/
theorem U_T (hL : 0 < L) (v : L2 ℤ) :
    holU L ν hb hL ((u1 β hb L).T v) = (csample L ν hb).T (holU L ν hb hL v) := by
  have h := Abelian.ext_single ((holU L ν hb hL).toContinuousLinearMap.comp (u1 β hb L).T)
    ((csample L ν hb).T.comp (holU L ν hb hL).toContinuousLinearMap) (fun m => by
      have hT : (u1 β hb L).T (lp.single 2 m 1) =
          ((Bessel.r β m.natAbs ^ L : ℝ) : ℂ) • lp.single 2 m 1 :=
        diag_single (fun m : ℤ => Bessel.r β m.natAbs ^ L) (fun i => abs_le_one
          (pow_nonneg (Bessel.r_nonneg hb _) L) (pow_le_one₀ (Bessel.r_nonneg hb _)
            (Bessel.r_le β _))) m 1
      show holU L ν hb hL ((u1 β hb L).T (lp.single 2 m 1)) =
        (csample L ν hb).T (holU L ν hb hL (lp.single 2 m 1))
      rw [hT, map_smul, holU_single, one_smul, T_mode])
  exact DFunLike.congr_fun h v

/-- Each flux probe corresponds to its Wilson-loop partner. -/
theorem U_A (hL : 0 < L) (x : ℝ) (v : L2 ℤ) :
    holU L ν hb hL ((u1 β hb L).A x v) = (csample L ν hb).A x (holU L ν hb hL v) := by
  have h := Abelian.ext_single ((holU L ν hb hL).toContinuousLinearMap.comp ((u1 β hb L).A x))
    (((csample L ν hb).A x).comp (holU L ν hb hL).toContinuousLinearMap) (fun m => by
      have hA : (u1 β hb L).A x (lp.single 2 m 1) = (1/2 : ℂ) • ket m +
          (phase x / 4) • ket (m + 1) + (conj (phase x) / 4) • ket (m - 1) :=
        Abelian.probe_ket' (phase x) m
      show holU L ν hb hL ((u1 β hb L).A x (lp.single 2 m 1)) =
        (csample L ν hb).A x (holU L ν hb hL (lp.single 2 m 1))
      rw [hA, holU_single, one_smul, A_mode, map_add, map_add, map_smul, map_smul, map_smul,
        holU_ket, holU_ket, holU_ket])
  exact DFunLike.congr_fun h v

theorem letters_map (hL : 0 < L) (a : Symbol ℝ) (v : L2 ℤ) :
    holU L ν hb hL ((u1 β hb L).letters a v) = (csample L ν hb).letters a (holU L ν hb hL v) := by
  cases a with
  | none => exact U_T L ν hb hL v
  | some x =>
    show holU L ν hb hL ((u1 β hb L).T ((u1 β hb L).A x ((u1 β hb L).T v))) =
      (csample L ν hb).T ((csample L ν hb).A x ((csample L ν hb).T (holU L ν hb hL v)))
    rw [U_T, U_A, U_T]

end Wilson

/-- An isometry that matches the vacua and intertwines every letter preserves every
response. -/
theorem iso_responses {I H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {A : I → H → H} {B : I → K → K} {Ω : H}
    {ω : K} (V : H →ₗᵢ[ℂ] K) (h0 : V Ω = ω) (h : ∀ i x, V (A i x) = B i (V x)) (w : List I) :
    response A Ω w = response B ω w := by
  have hw : V (word A Ω w) = word B ω w := by
    induction w with
    | nil => exact h0
    | cons i w ih => rw [word, word, h, ih]
  rw [response, response, ← hw, ← h0, LinearIsometry.inner_map_map]

section Tables
variable (ν : Measure (Fin L → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] {β : ℝ}
  (hb : 0 ≤ β)

/-- **Wilson's theory on `L` links has the tables of the flux model** with transfer factors
`r β |m| ^ L`, for every law of the temporal gauge transformations. -/
theorem tables_agree (hL : 0 < L) (w : List (Symbol ℝ)) :
    (lattice L ν hb).table w = (u1 β hb L).table w :=
  (iso_responses (holU L ν hb hL) (U_vac L ν hb hL) (letters_map L ν hb hL) w).symm

end Tables

/-! ## Several transfer steps per letter -/

variable {β : ℝ} (hb : 0 ≤ β)

theorem iterate_apply (n : ℕ) (v : L2 ℤ) (k : ℤ) :
    ((⇑(u1 β hb L).T)^[n] v) k = ((Bessel.r β k.natAbs ^ (L * n) : ℝ) : ℂ) * v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((Bessel.r β k.natAbs ^ L : ℝ) : ℂ) * ((⇑(u1 β hb L).T)^[n] v) k = _
    rw [ih, Nat.mul_succ, pow_add]
    push_cast
    ring

theorem u1_iterate (n : ℕ) (v : L2 ℤ) : (u1 β hb (L * n)).T v = (⇑(u1 β hb L).T)^[n] v := by
  refine lp.ext (funext fun k => ?_)
  rw [iterate_apply]
  rfl

theorem u1_spread {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (u1 β hb L).table (Abelian.spread n w) = (u1 β hb (L * n)).table w :=
  Abelian.table_spread (u1 β hb L) (u1 β hb (L * n)) hn (u1_iterate L hb n) rfl
    (fun _ _ => rfl) w

/-- With `n` transfer steps per letter, Wilson's tables on `L` links are those of the flux model
with transfer factors `r β |m| ^ (L n)`. -/
theorem lattice_spread (ν : Measure (Fin L → Circle)) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (lattice L ν hb).table (Abelian.spread n w) = (u1 β hb (L * n)).table w := by
  rw [tables_agree L ν hb hL, u1_spread L hb hn]

/-- **Continuum limit on a circle of links.** If `β → ∞` while the numbers of links `L` and of
transfer steps per letter `n` satisfy `L n/β → τ`, Wilson's tables converge to the continuum
theory. -/
theorem lattice_tendsto {ι : Type*} {l : Filter ι} {β : ι → ℝ} {L n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hL : ∀ k, 0 < L k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β l atTop) (hLn : Tendsto (fun k => (L k : ℝ) * n k / β k) l (𝓝 τ))
    (w : List (Symbol ℝ)) :
    Tendsto (fun k => (lattice (L k) (links (L k)) (hβ0 k)).table (Abelian.spread (n k) w)) l
      (𝓝 ((u1Limit τ hτ).table w)) := by
  have e : (fun k => (lattice (L k) (links (L k)) (hβ0 k)).table (Abelian.spread (n k) w)) =
      fun k => (u1 (β k) (hβ0 k) (L k * n k)).table w :=
    funext fun k => lattice_spread (L k) (hβ0 k) (links (L k)) (hL k) (hn1 k) w
  rw [e]
  refine u1_tendsto hβ0 hτ hβ ?_ w
  simpa only [Nat.cast_mul] using hLn

/-- **The area law on a circle of links.** Two Wilson-loop probes `2n` transfer steps apart
have the continuum correlation `1/4 + e^{-τ} cos (x - y)/8`. -/
theorem lattice_area {ι : Type*} {l : Filter ι} {β : ι → ℝ} {L n : ι → ℕ} {τ : ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hL : ∀ k, 0 < L k) (hn1 : ∀ k, 1 ≤ n k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β l atTop) (hLn : Tendsto (fun k => (L k : ℝ) * n k / β k) l (𝓝 τ))
    (x y : ℝ) :
    Tendsto (fun k => (lattice (L k) (links (L k)) (hβ0 k)).table
      (Abelian.spread (n k) [some y, some x])) l
      (𝓝 ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ)) := by
  rw [← u1Limit_pair τ hτ x y]
  exact lattice_tendsto hβ0 hL hn1 hτ hβ hLn _

end
end Theory.EuclideanWord.Links
