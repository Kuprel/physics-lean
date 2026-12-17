import FromAxioms.EntropyReadings

/-!
# Heat accounting on a perturbed Killing horizon

On the caustic-free affine interval from the bifurcation surface to
a stationary cut, differentiate A - λθA using the two-dimensional
screen equation. The shear and expansion errors are quadratic for
uniformly small first-order deformations.

Entropy lost by an exterior system is a distinct measurement. The
finite probe comparison bounds its rate at each positive mass.
-/
namespace FromAxioms
noncomputable section
open Real MeasureTheory Filter Topology Set SourceNode AreaCapacity EntropyReadings

/-- The limiting reference response per unit mass is the inverse
temperature. The protocol measures the entropy change independently. -/
def SourceNode.A19.captureTest (R : Region) (G ℏ : ℝ) : Prop :=
  ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Ioo 0 M,
    steps p.entropy m (hawking G ℏ m)⁻¹

namespace CaptureReadings

variable {G ℏ L κ A : ℝ} {R : Region}

theorem heat (hG : 0 < G) (hh : 0 < ℏ) (test : A19.captureTest R G ℏ) :
    HeatLaw R G ℏ := by
  intro M p available m hm
  have h := rate (p.smooth m hm).hasDerivAt (test M p available m hm)
  have pos := hawking_pos hG hh hm.1
  exact (mul_le_mul_of_nonneg_left h pos.le).trans_eq (mul_inv_cancel₀ pos.ne')

theorem count (hG : 0 < G) (hh : 0 < ℏ) (cap : Capturable R G A)
    (test : A19.captureTest R G ℏ) (W : ℕ) (read : R.reads W) :
    (W : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  count_from_capture hG hh cap (heat hG hh test) W read

theorem capacity (hG : 0 < G) (hh : 0 < ℏ) (cap : Capturable R G A)
    (test : A19.captureTest R G ℏ) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  finite_capacity R.one (count hG hh cap test)

open LightSheets Raychaudhuri Horizon Holography Asymptotics
open scoped Interval

def theta (B : Beam) := expansion B.J B.V
def shearSq (B : Beam) (t : ℝ) :=
  let S := shear (deformation B.J B.V t)
  (S * S).trace

theorem shear_nonneg (B : Beam) (t : ℝ) : 0 ≤ shearSq B t :=
  trace_sq_symm_nonneg _ (shear_isSymm _)

def change (B : Beam) (L : ℝ) := B.area L - B.area 0
def moment (B : Beam) (f : ℝ → ℝ) (t : ℝ) := t * f t * B.area t
def flux (B : Beam) (L κ : ℝ) := κ * ∫ t in (0:ℝ)..L, moment B B.energy t
def loss (B : Beam) (L : ℝ) := ∫ t in (0:ℝ)..L, moment B (shearSq B) t
def correction (B : Beam) (t : ℝ) := shearSq B t - (theta B t)^2/2

/-- Affine parameter zero is the bifurcation cut, so the Killing
generator on the horizon is κt times the affine tangent. -/
structure Segment (B : Beam) (G L : ℝ) : Prop where
  length : 0 ≤ L
  regular : ∀ t ∈ Icc 0 L, 0 < B.area t
  motion : ∀ t ∈ Icc 0 L, Deviation B.J B.V B.K t
  irrotational : ∀ t ∈ Icc 0 L, twist (deformation B.J B.V t) = 0
  curvature : ∀ t ∈ Icc 0 L, RiemannSymmetries (B.R t)
  field : ∀ t ∈ Icc 0 L, ∃ f : ℝ, contraction (B.R t) - (8 * π * G) • B.T t = f • eta
  final : theta B L = 0
  matter : IntervalIntegrable (moment B B.energy) volume 0 L
  shear : IntervalIntegrable (moment B (shearSq B)) volume 0 L
  optics : IntervalIntegrable (moment B (correction B)) volume 0 L

variable {B : Beam}

theorem derivative (arc : Segment B G L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (fun x => B.area x - x * theta B x * B.area x)
      (8 * π * G * moment B B.energy t + moment B (correction B) t) t := by
  have motion := arc.motion t ht
  have pos : (B.J t).det ≠ 0 := (arc.regular t ht).ne'
  have da : HasDerivAt B.area (theta B t * B.area t) t :=
    area_rate _ _ _ motion.velocity pos
  obtain ⟨f,hf⟩ := arc.field t ht
  have htide : (B.K t).trace = 8 * π * G * B.energy t :=
    null_einstein (arc.curvature t ht) _ _ f hf
  have dt := raychaudhuri_two _ _ _ _ motion pos
  rw [arc.irrotational t ht,zero_mul,Matrix.trace_zero,sub_zero,htide] at dt
  change HasDerivAt (theta B)
    (-((theta B t)^2/2) - shearSq B t - 8 * π * G * B.energy t) t at dt
  apply (da.sub (((hasDerivAt_id' t).mul dt).mul da)).congr_deriv
  simp only [moment,correction,Pi.mul_apply]
  ring

theorem identity (arc : Segment B G L) :
    8 * π * G * (∫ t in (0:ℝ)..L, moment B B.energy t) +
      (∫ t in (0:ℝ)..L, moment B (correction B) t) = change B L := by
  have work := arc.matter.const_mul (8 * π * G)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := L) (f := fun t => B.area t - t * theta B t * B.area t)
    (f' := fun t => 8 * π * G * moment B B.energy t + moment B (correction B) t)
    (fun _ ht => derivative arc (by rwa [uIcc_of_le arc.length] at ht)) (work.add arc.optics)
  rw [intervalIntegral.integral_add work arc.optics,intervalIntegral.integral_const_mul] at e
  simpa only [change,arc.final,mul_zero,zero_mul,sub_zero] using e

/-- A uniformly controlled family near zero perturbation. Only
first-order bounds on the two optical amplitudes are required. -/
structure Small (B : Beam) (L D ε : ℝ) : Prop where
  cap : ∀ t ∈ Icc 0 L, B.area t ≤ D
  expansion : ∀ t ∈ Icc 0 L, |theta B t| ≤ D * |ε|
  amplitude : ∀ t ∈ Icc 0 L, √(shearSq B t) ≤ D * |ε|

variable {D ε : ℝ}

theorem estimates (h : Small B L D ε) (t : ℝ) (ht : t ∈ Icc 0 L) :
    |shearSq B t| ≤ D^2 * ε^2 ∧ |correction B t| ≤ D^2 * ε^2 := by
  have pos := shear_nonneg B t
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.amplitude t ht) 2
  rw [sq_sqrt pos,mul_pow,sq_abs] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) (h.expansion t ht) 2
  rw [sq_abs,mul_pow,sq_abs] at b
  rw [abs_of_nonneg pos,correction,abs_le]
  exact ⟨a,by constructor <;> linarith [sq_nonneg (theta B t)]⟩

theorem error_bound (arc : Segment B G L) (small : Small B L D ε)
    (f : ℝ → ℝ) (hf : ∀ t ∈ Icc 0 L, |f t| ≤ D^2 * ε^2) :
    |∫ t in (0:ℝ)..L, moment B f t| ≤ L^2 * D^3 * ε^2 := by
  have m (t : ℝ) (ht : t ∈ Ι (0:ℝ) L) :
      ‖moment B f t‖ ≤ L * (D^2 * ε^2) * D := by
    rw [uIoc_of_le arc.length] at ht
    have hs := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs,moment,abs_mul,abs_mul,abs_of_nonneg hs.1,
      abs_of_pos (arc.regular t hs)]
    exact mul_le_mul (mul_le_mul hs.2 (hf t hs) (abs_nonneg _) arc.length)
      (small.cap t hs) (arc.regular t hs).le
      (mul_nonneg arc.length (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const m
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg arc.length] at h
  exact h.trans_eq (by ring)

theorem first_law (hG : 0 < G) (hk : 0 < κ) (B : ℝ → Beam)
    (family : ∀ᶠ ε in 𝓝 0, Segment (B ε) G L ∧ Small (B ε) L D ε) :
    (fun ε => loss (B ε) L) =O[𝓝 0] (fun ε : ℝ => ε^2) ∧
    (fun ε => flux (B ε) L κ - κ * change (B ε) L / (8 * π * G))
      =o[𝓝 0] (fun ε : ℝ => ε) := by
  constructor
  · apply isBigO_iff.mpr
    refine ⟨L^2 * D^3, ?_⟩
    filter_upwards [family] with ε h
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε)]
    exact error_bound h.1 h.2 _ fun t ht => (estimates h.2 t ht).1
  · apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (by decide : 1 < 2))
    apply isBigO_iff.mpr
    refine ⟨κ / (8 * π * G) * (L^2 * D^3), ?_⟩
    filter_upwards [family] with ε h
    have d : 0 < 8 * π * G := by positivity
    have e : flux (B ε) L κ - κ * change (B ε) L / (8 * π * G) =
        -(κ / (8 * π * G)) * (∫ t in (0:ℝ)..L, moment (B ε) (correction (B ε)) t) := by
      rw [← identity h.1,flux]
      field_simp
      ring
    rw [e,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (div_pos hk d),
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε),mul_assoc (κ / (8 * π * G))]
    exact mul_le_mul_of_nonneg_left
      (error_bound h.1 h.2 _ fun t ht => (estimates h.2 t ht).2) (div_pos hk d).le

end CaptureReadings
end
end FromAxioms
