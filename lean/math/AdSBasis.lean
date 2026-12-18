import math.AdSGreen
import math.AdSMoments

/-!
# The radial Hilbert basis

Use half-densities to put the physical scalar product on ordinary L²(0,1).
The common multiplier sqrt(weight) converts each Jacobi polynomial into
the half-density of the corresponding physical radial mode.
-/
namespace Theory.AdSNormal
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section

abbrev radialSpace := Lp ℂ 2 (volume.restrict (Ioo (0:ℝ) 1))
def root (b a x : ℝ) := Real.sqrt (weight b a x)

variable {a b : ℝ} (hb : 0 < b) (ha : 0 < a)

theorem root_sq (b a : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    root b a x ^ 2 = weight b a x := Real.sq_sqrt (weight_pos b a hx).le

theorem physical_density (d l Δ : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Real.sqrt (bulkWeight d x) * mode d l Δ n x =
      root (left d Δ) (right d l) x * poly (left d Δ) (right d l) n x := by
  have h : 0 < bulkWeight d x := powers_pos _ _ hx
  have hp : 0 < envelope l Δ x := powers_pos _ _ hx
  rw [mode, root, ← measure_identity d l Δ hx, Real.sqrt_mul h.le,
    Real.sqrt_sq hp.le,mul_assoc]

include ha hb in
theorem half_mem {u : ℝ → ℝ} (hu : Continuous u) :
    MemLp (fun x => (↑(root b a x * u x) : ℂ)) 2 (volume.restrict (Ioo 0 1)) := by
  rw [memLp_two_iff_integrable_sq_norm (by unfold root weight powers; fun_prop)]
  apply (weighted_int hb ha (hu.pow 2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.pow_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,root_sq _ _ hx]

def vector (n : ℕ) : radialSpace :=
  (half_mem hb ha (poly_smooth b a n).continuous).toLp _

theorem vector_ae (n : ℕ) :
    ⇑(vector hb ha n) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun x => (↑(root b a x * poly b a n x) : ℂ) :=
  (half_mem hb ha (poly_smooth _ _ _).continuous).coeFn_toLp

theorem vector_ne (n : ℕ) : vector hb ha n ≠ 0 := by
  intro he
  have hv := vector_ae hb ha n
  rw [he] at hv
  have h : poly b a n =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun _ => (0:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hv,
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0:ℝ) 1))] with x hx hz h0
    have hn : 0 < root b a x := Real.sqrt_pos.mpr (weight_pos b a hx)
    rw [h0,Pi.zero_apply, eq_comm, Complex.ofReal_eq_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn.ne'
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  have e := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h
    (poly_smooth _ _ _).continuous.continuousOn continuousOn_const (left_mem_Icc.mpr zero_le_one)
  simp at e

theorem vector_orthogonal {n m : ℕ} (hne : n ≠ m) :
    ⟪vector hb ha n,vector hb ha m⟫_ℂ = 0 := by
  rw [L2.inner_def]
  conv_rhs => rw [← Complex.ofReal_zero, ← orthogonal hb ha hne,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,vector_ae hb ha n,
    vector_ae hb ha m] with x hx hn hm
  rw [hn,hm,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← root_sq _ _ hx]
  congr 1
  ring

theorem vector_total (f : radialSpace) (hf : ∀ n, ⟪vector hb ha n,f⟫_ℂ = 0) : f = 0 := by
  let g : ℝ → ℂ := fun x => (root b a x : ℂ) * f x
  have hm : MemLp (fun x => (root b a x : ℂ)) 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
    simpa using half_mem hb ha (continuous_const (y := (1:ℝ)))
  have hg : IntegrableOn g (Ioo 0 1) := hm.integrable_mul (Lp.memLp f)
  have hz : ∀ n : ℕ, (∫ x in Ioo (0:ℝ) 1, (poly b a n x:ℂ) * g x) = 0 := by
    intro n
    rw [← hf n,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [vector_ae hb ha n] with x hx
    rw [hx,RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul]
    unfold g
    ring
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioo,poly_total hb ha hg hz,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0:ℝ) 1))] with x hx h h0
  have hn : 0 < root b a x := Real.sqrt_pos.mpr (weight_pos b a hx)
  rw [h0,Pi.zero_apply]
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hn.ne')

def unitVector (n : ℕ) := ((‖vector hb ha n‖ : ℂ)⁻¹) • vector hb ha n

theorem orthonormal : Orthonormal ℂ (unitVector hb ha) := by
  constructor
  · intro n
    have h := norm_ne_zero_iff.mpr (vector_ne hb ha n)
    simp [unitVector,norm_smul,h]
  · intro n m h
    rw [unitVector,unitVector,inner_smul_left,inner_smul_right,vector_orthogonal hb ha h,
      mul_zero,mul_zero]

theorem dense :
    (Submodule.span ℂ (Set.range (unitVector hb ha)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  apply vector_total hb ha f
  intro n
  have e := (Submodule.mem_orthogonal _ _).mp hf _
    (Submodule.subset_span (Set.mem_range_self n))
  rw [unitVector,inner_smul_left] at e
  have hn := norm_ne_zero_iff.mpr (vector_ne hb ha n)
  exact (mul_eq_zero.mp e).resolve_left (by simp [hn])

def basis : HilbertBasis ℕ ℂ radialSpace :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal hb ha) (dense hb ha)

theorem basis_eq (n : ℕ) : basis hb ha n = unitVector hb ha n := by
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]

end
end Theory.AdSNormal
