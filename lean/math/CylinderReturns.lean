import math.CylinderSlice

/-!
# Spatial and temporal returns on a shell

The squared spatial radius of the unit hyperboloid is the scale u.
The same inverse power signal describes an angular comparison and the
return of a single packet after a global time translation.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Real EventGeometry.Feedback PacketFamily
open scoped InnerProductSpace Quaternion ComplexConjugate

def signal (d : ℕ) (u x : ℝ) := law d (1+u*x)
def aperture (t : ℝ) := (1-cos t)/2
def Radius.height (r : Radius) := r.scale^2

theorem Radius.height_nonneg (r : Radius) : 0 ≤ r.height := sq_nonneg _

theorem Radius.height_pos {r : Radius} (h : 0 < r.r) : 0 < r.height :=
  sq_pos_of_pos (Radius.scale_pos h)

theorem Radius.height_inj {r s : Radius} (h : r.height = s.height) : r = s := by
  have e := (sq_eq_sq₀ r.scale_nonneg s.scale_nonneg).mp h
  rw [scale,scale, div_eq_div_iff r.factor_pos.ne' s.factor_pos.ne', factor, factor] at e
  have z : (r.r-s.r)*(1+r.r*s.r) = 0 := by linarith
  have a := r.nonneg
  have b := s.nonneg
  have k : r.r = s.r := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))
  cases r
  cases s
  simp_all only

theorem Radius.exists_height {u : ℝ} (h : 0 ≤ u) : ∃ r : Radius, r.height = u := by
  let v : Slice := ⟨√(1+u), √u • (1:ℍ), by positivity, by
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
      sq_sqrt (by positivity), sq_sqrt h, add_sub_cancel_right]⟩
  obtain ⟨r,x,e⟩ := cover v
  refine ⟨r,?_⟩
  rw [height, ← point_scale r x, e]
  change ‖√u • (1:ℍ)‖^2 = _
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sq_sqrt h]

theorem shell_base (r : Radius) (x y : Sphere) :
    base r r x y = 1 + r.height*((1-cosine x y)/2) := by
  rw [base_eq, sub_self, Radius.height, Radius.scale, div_pow, sq r.factor]
  ring

theorem return_kernel (r : Radius) (x : Sphere) (t : ℝ) :
    kernel (r.site x) (drift t (r.site x)) = ((1-phase t*(r.r:ℂ)^2)^2)⁻¹ := by
  simp only [kernel, ratio, drift, Radius.site, Complex.conj_ofReal, cosine_self,
    Complex.ofReal_one]
  ring_nf

theorem phase_distance (r : Radius) (t : ℝ) :
    Complex.normSq (1-phase t*(r.r:ℂ)^2) = r.factor^2*(1+r.height*aperture t) := by
  rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul, phase_unit, map_pow,
    Complex.normSq_ofReal, one_mul, one_mul, Complex.conj_re,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, phase_re]
  have h := r.factor_pos
  rw [Radius.height,Radius.scale,aperture]
  field_simp
  unfold Radius.factor
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Model
variable (B : Model H)

theorem angular (p : ℕ) (r : Radius) (x y : Sphere) :
    B.compareAt p r r x y = signal (p+2) r.height ((1-cosine x y)/2) := by
  rw [born_real,shell_base,signal]

variable [CompleteSpace H]

def afterTime (p : ℕ) (r : Radius) (x : Sphere) (t : ℝ) :=
  born (B.packet p (r.site x)) ((B.step p).U t (B.packet p (r.site x)))

theorem packet_phase (p : ℕ) (s : Site) (t : ℝ) :
    (B.step p).U t (B.packet p s) = phase t ^ (p+2) • B.packet p (drift t s) := by
  rw [step, packet, flow_state]
  apply Subtype.ext
  change evolve p (B.pack p) (advance t (some (0,s))) =
    phase t ^ (p+2) • evolve p (B.pack p) (some (0,drift t s))
  simp [advance,evolve,drift_zero,phase]

theorem temporal (p : ℕ) (r : Radius) (x : Sphere) (t : ℝ) :
    B.afterTime p r x t = signal (p+2) r.height (aperture t) := by
  rw [afterTime, born_eq, LinearIsometryEquiv.norm_map, B.packet_phase, inner_smul_right,
    packet_inner, packet_norm, Radius.weight_site, Complex.normSq_mul, map_pow,
    phase_unit, one_pow, one_mul, return_kernel, map_pow, Complex.normSq_inv, map_pow,
    phase_distance, inv_pow, ← pow_mul, mul_pow, signal, law, law, ← mul_inv,
    ← mul_pow r.factor r.factor, ← sq r.factor, mul_inv, div_eq_mul_inv, inv_inv, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (by have := r.factor_pos; positivity), one_mul]

theorem comparison (p : ℕ) (r : Radius) (x y z : Sphere) (t : ℝ)
    (h : cosine x y = cos t) :
    B.compareAt p r r x y = B.afterTime p r z t := by
  rw [B.angular,B.temporal,h,aperture]

end Model
end
end Theory.Cylinder

