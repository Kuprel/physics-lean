import FromAxioms.Holography
import FromAxioms.Curvature

/-!
# Light sheets and Bekenstein's bound

We use c = k_B = 1 and keep G and ℏ. In an adapted orthonormal frame the ray is
k = (1,1,0,0). Summing the two transverse tidal entries gives Ric(k,k). Thus the
cosmological term drops out of Einstein's equation before any differential inequality
is used. The geodesic deviation equation and the two local entropy inequalities are
explicit hypotheses. We allow a final caustic by continuity.

Rays may have different affine lengths and carry an arbitrary measure. In the slab
argument two initially parallel families are paired. The energy is the integral of
the null energy on the initial transverse measure. Identifying that energy with the
mass of an isolated body requires the usual physical assumptions.
-/

namespace FromAxioms.LightSheets

open Set MeasureTheory Filter Topology Real Matrix
open FromAxioms.Horizon FromAxioms.Raychaudhuri FromAxioms.Holography

/-! ## The screen seen by a light ray -/

abbrev Tensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Form := Matrix (Fin 4) (Fin 4) ℝ
abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ

def ray : Fin 4 → ℝ := ![1, 1, 0, 0]

theorem null_ray : IsLightRay ray := by
  simp [ray, lightRay_vec]

/-- The Ricci contraction in an orthonormal frame of signature (-,+,+,+). -/
def contraction (R : Tensor) : Form :=
  Matrix.of fun b e => -R 0 b 0 e + R 1 b 1 e + R 2 b 2 e + R 3 b 3 e

/-- R(a,k,b,k) on the two spacelike directions perpendicular to the ray. -/
def tidal (R : Tensor) : Screen :=
  Matrix.of fun i j => quad (Matrix.of fun b e => R i.succ.succ b j.succ.succ e) ray

structure RiemannSymmetries (R : Tensor) : Prop where
  skew : ∀ a b c e, R a b c e = -R b a c e
  pair : ∀ a b c e, R a b c e = R c e a b

theorem tidal_symm {R : Tensor} (h : RiemannSymmetries R) : (tidal R).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tidal, Matrix.of_apply, ray, quad_vec]
  simp [h.pair, add_comm, add_left_comm]

/-- The time and longitudinal contributions cancel, leaving just the screen trace. -/
theorem screen_trace {R : Tensor} (h : RiemannSymmetries R) :
    (tidal R).trace = quad (contraction R) ray := by
  have hl : ∀ a c e, R a a c e = 0 := by
    intro a c e
    linarith [h.skew a a c e]
  have hr : ∀ a b c, R a b c c = 0 := fun a b c => (h.pair a b c c).trans (hl c a b)
  have he : R 1 0 1 0 = R 0 1 0 1 := by
    rw [h.skew 1 0 1 0, h.pair 0 1 1 0, h.skew 1 0 0 1, neg_neg]
  simp [tidal, ray, Matrix.trace, Fin.sum_univ_two, quad_vec, contraction, hl, hr, he]
  ring

theorem null_einstein {R : Tensor} (h : RiemannSymmetries R) (T : Form) (G f : ℝ)
    (hE : contraction R - (8 * π * G) • T = f • eta) :
    (tidal R).trace = 8 * π * G * quad T ray := by
  rw [screen_trace h, light_ray_relation _ _ _ _ hE _ null_ray]

section AtAnEvent

open FromAxioms.Curvature

variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (δ : Fin 4 → Derivation ℝ A A) (Γ : Fin 4 → Matrix (Fin 4) (Fin 4) A)
variable (g gi : Matrix (Fin 4) (Fin 4) A) (ev : A →ₐ[ℝ] ℝ)

/-- Lower the first index, then evaluate the curvature in an adapted frame. -/
def atEvent : Tensor := fun a b c e => ev ((g * curvature δ Γ c e) a b)

theorem atEvent_symmetries (hδ : Commuting δ) (ht : TorsionFree Γ) (hg : gᵀ = g)
    (hc : Compatible δ Γ g) : RiemannSymmetries (atEvent δ Γ g ev) := by
  constructor
  · intro a b c e
    have h := congrFun (congrFun (lowered_curvature_antisymm δ Γ g hδ hg hc c e) b) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [atEvent, h, map_neg]
    rfl
  · intro a b c e
    exact congrArg ev (lowered_curvature_pair_symm δ Γ g hδ ht hg hc a b c e)

theorem atEvent_contraction (hi : g * gi = 1) (hframe : gi.map ev = eta) :
    contraction (atEvent δ Γ g ev) = (ricci δ Γ).map ev := by
  have h : ∀ a b, ev (gi a b) = eta a b := fun a b => congrFun (congrFun hframe a) b
  ext b e
  rw [Matrix.map_apply, ricci_eq_sum_lowered δ Γ g gi hi]
  simp [contraction, atEvent, h, eta, Fin.sum_univ_four]

/-- Specialize the tensor field equation at a point in an orthonormal frame. -/
theorem atEvent_einstein (hi : g * gi = 1) (hframe : g.map ev = eta)
    (G Λ : ℝ) (T : Matrix (Fin 4) (Fin 4) A)
    (hE : einstein δ Γ g gi + Λ • g = (8 * π * G) • T) :
    ∃ f : ℝ, contraction (atEvent δ Γ g ev) - (8 * π * G) • T.map ev = f • eta := by
  have hη : eta * eta = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eta, Matrix.mul_apply, Fin.sum_univ_four]
  have hi' : gi.map ev = eta := by
    calc gi.map ev = eta * (eta * gi.map ev) := by rw [← mul_assoc, hη, one_mul]
      _ = eta := by
        rw [← hframe, ← Matrix.map_mul, hi, Matrix.map_one _ (map_zero ev) (map_one ev), mul_one]
  refine ⟨ev ((1 / 2 : ℝ) • Curvature.scalar δ Γ gi) - Λ, ?_⟩
  rw [atEvent_contraction δ Γ g gi ev hi hi', ← hframe]
  ext i j
  have e := congrArg ev (congrFun (congrFun hE i) j)
  simp only [einstein, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, map_add, map_sub, map_mul, map_smul] at e ⊢
  linarith

end AtAnEvent

/-! ## From the local hypotheses to the last cut -/

/-- Data on a ray with its transverse Jacobi matrix J and velocity V. -/
structure Beam where
  J : ℝ → Screen
  V : ℝ → Screen
  R : ℝ → Tensor
  T : ℝ → Form
  s : ℝ → ℝ
  ds : ℝ → ℝ

namespace Beam

def K (B : Beam) (x : ℝ) : Screen := tidal (B.R x)
def area (B : Beam) (x : ℝ) : ℝ := (B.J x).det
def energy (B : Beam) (x : ℝ) : ℝ := quad (B.T x) ray
noncomputable def entropy (B : Beam) (L : ℝ) : ℝ := ∫ x in 0..L, B.s x * B.area x

/-- Propagation along a beam, before choosing an initial entropy condition.
The metric term f includes the scalar curvature and any cosmological constant.
A positive determinant is needed only before the final cut. -/
structure Evolution (B : Beam) (G ℏ L : ℝ) : Prop where
  length : 0 ≤ L
  riemann : ∀ x ∈ Icc 0 L, RiemannSymmetries (B.R x)
  einstein : ∀ x ∈ Icc 0 L, ∃ f : ℝ, contraction (B.R x) - (8 * π * G) • B.T x = f • eta
  deviation : ∀ x ∈ Icc 0 L, Deviation B.J B.V B.K x
  regular : ∀ x ∈ Ico 0 L, 0 < B.area x
  twistFree : (deformation B.J B.V 0).IsSymm
  flow : ContinuousOn B.s (Icc 0 L)
  rate : ∀ x ∈ Ioo 0 L, HasDerivAt B.s (B.ds x) x
  gradient : ∀ x ∈ Ioo 0 L, B.ds x ≤ 2 * π / ℏ * B.energy x

/-- The general bound allows a nonzero incoming entropy flux. -/
structure Conditions (B : Beam) (G ℏ L : ℝ) : Prop extends B.Evolution G ℏ L where
  initial : B.s 0 ≤ -expansion B.J B.V 0 / (4 * (G * ℏ))

variable {B : Beam} {G ℏ L : ℝ}

/-- Start just outside the matter on a nonexpanding cut. No area law for
information on that cut is needed. -/
theorem Evolution.of_empty_cut (H : B.Evolution G ℏ L) (hG : 0 < G) (hh : 0 < ℏ)
    (empty : B.s 0 = 0) (inward : expansion B.J B.V 0 ≤ 0) : B.Conditions G ℏ L := by
  refine ⟨H, ?_⟩
  rw [empty]
  exact div_nonneg (neg_nonneg.mpr inward) (by positivity)

theorem Conditions.trace (H : Conditions B G ℏ L) (x : ℝ) (hx : x ∈ Icc 0 L) :
    (B.K x).trace = 8 * π * G * B.energy x := by
  obtain ⟨f, hf⟩ := H.einstein x hx
  exact null_einstein (H.riemann x hx) _ _ f hf

theorem Conditions.symm (H : Conditions B G ℏ L) (x : ℝ) (hx : x ∈ Icc 0 L) :
    (B.K x).IsSymm :=
  tidal_symm (H.riemann x hx)

theorem Conditions.area_continuous (H : Conditions B G ℏ L) :
    ContinuousOn B.area (Icc 0 L) := by
  have hc : ContinuousOn B.J (Icc 0 L) := fun x hx =>
    (continuousAt_of_hasDerivAt (H.deviation x hx).velocity).continuousWithinAt
  exact (continuous_id (X := Screen)).matrix_det.comp_continuousOn hc

theorem Conditions.before_cut (H : Conditions B G ℏ L) (hG : 0 < G) (hh : 0 < ℏ)
    {t : ℝ} (ht : t ∈ Ico 0 L) :
    B.entropy t ≤ (B.area 0 - B.area t) / (4 * (G * ℏ)) := by
  have hc : Icc (0 : ℝ) t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2.le
  have ho : Ioo (0 : ℝ) t ⊆ Ioo 0 L := Ioo_subset_Ioo_right ht.2.le
  have hdet : ∀ x ∈ Icc 0 t, 0 < (B.J x).det :=
    fun x hx => H.regular x ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hd : ∀ x ∈ Icc 0 t, Deviation B.J B.V B.K x := fun x hx => H.deviation x (hc hx)
  have hs := twist_free_stays_twist_free B.J B.V B.K t hd (fun x hx => (hdet x hx).ne')
    (fun x hx => H.symm x (hc hx)) H.twistFree
  refine covariant_entropy_bound_for_bundle B.J B.V B.K B.s B.ds (G * ℏ) t (by positivity)
    ht.1 hd hdet hs (H.flow.mono hc) (fun x hx => H.rate x (ho hx)) ?_ H.initial
  intro x hx
  rw [H.trace x (Ioo_subset_Icc_self (ho hx))]
  exact (H.gradient x (ho hx)).trans_eq (by field_simp; ring)

/-- Send the cut to the end of the ray. No inverse at a caustic is used. -/
theorem Conditions.bound (H : Conditions B G ℏ L) (hG : 0 < G) (hh : 0 < ℏ) :
    B.entropy L ≤ (B.area 0 - B.area L) / (4 * (G * ℏ)) := by
  rcases H.length.eq_or_lt with h | h
  · subst L
    simp [entropy]
  have hA := H.area_continuous
  have hI : IntervalIntegrable (fun x => B.s x * B.area x) volume 0 L :=
    (H.flow.mul hA).intervalIntegrable_of_Icc h.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
  rw [uIcc_of_le h.le] at hc
  have hs : ContinuousOn B.entropy (Icc 0 L) := hc
  have hb : ContinuousOn (fun x => (B.area 0 - B.area x) / (4 * (G * ℏ))) (Icc 0 L) :=
    (continuousOn_const.sub hA).div_const _
  have hm : L ∈ Icc (0 : ℝ) L := right_mem_Icc.mpr h.le
  have hf := nhdsWithin_le_of_mem (Icc_mem_nhdsLT h)
  refine le_of_tendsto_of_tendsto ((hs L hm).tendsto.mono_left hf)
    ((hb L hm).tendsto.mono_left hf) ?_
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  exact H.before_cut hG hh ⟨ht.1.le, ht.2⟩

end Beam

variable {X : Type*} [MeasurableSpace X]

/-- Integrate over the generators. The measure may include arbitrary transverse weights
and the stopping parameter may vary from ray to ray. -/
theorem light_sheet_bound (μ : Measure X) (B : X → Beam) (length : X → ℝ)
    {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ)
    (H : ∀ᵐ y ∂μ, (B y).Conditions G ℏ (length y))
    (hs : Integrable (fun y => (B y).entropy (length y)) μ)
    (ha : Integrable (fun y => (B y).area 0) μ)
    (hb : Integrable (fun y => (B y).area (length y)) μ) :
    (∫ y, (B y).entropy (length y) ∂μ) ≤
      ((∫ y, (B y).area 0 ∂μ) - ∫ y, (B y).area (length y) ∂μ) / (4 * (G * ℏ)) := by
  rw [← integral_sub ha hb, ← integral_div]
  refine integral_mono_ae hs ((ha.sub hb).div_const _) ?_
  filter_upwards [H] with y hy
  exact hy.bound hG hh

end FromAxioms.LightSheets
