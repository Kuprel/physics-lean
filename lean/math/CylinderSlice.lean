import math.CylinderBorn
import math.AdSRapidity
import math.AdSGlobalTime

/-!
# An equal-time AdS₅ slice from normalized probabilities

The Lorentz pairing is computed directly on the future sheet, embedded
in the signature (2,4) hyperboloid of the global coordinate model. Every
point on this sheet occurs. The angular label is immaterial at the center.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open Real EuclideanWord.SU2Haar
open scoped InnerProductSpace Quaternion

abbrev Slice := Rapidity ℍ

def Radius.scale (r : Radius) := 2*r.r/r.factor

theorem Radius.scale_nonneg (r : Radius) : 0 ≤ r.scale :=
  div_nonneg (mul_nonneg zero_le_two r.nonneg) r.factor_pos.le

theorem Radius.scale_pos {r : Radius} (hr : 0 < r.r) : 0 < r.scale :=
  div_pos (mul_pos two_pos hr) r.factor_pos

def point (r : Radius) (x : Sphere) : Slice where
  time := (1+r.r^2)/r.factor
  vec := r.scale • (x:ℍ)
  pos := div_pos (by positivity) r.factor_pos
  unit := by
    rw [norm_smul, norm_su2, mul_one, Real.norm_eq_abs, abs_of_nonneg r.scale_nonneg,
      Radius.scale, div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero 2 r.factor_pos.ne')]
    unfold Radius.factor
    ring

theorem point_scale (r : Radius) (x : Sphere) : ‖(point r x).vec‖ = r.scale := by
  simp only [point, norm_smul, norm_su2, mul_one, Real.norm_eq_abs, abs_of_nonneg r.scale_nonneg]

def asAmbient (u : Slice) : PoincareAdS.Ambient 3 :=
  (u.time, u.vec.re, ![u.vec.imI, u.vec.imJ, u.vec.imK])

theorem on_ads (u : Slice) : asAmbient u ∈ PoincareAdS.hyperboloid 3 1 := by
  have h := u.unit
  rw [sq ‖u.vec‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def'] at h
  change PoincareAdS.quad (asAmbient u) = _
  simp [PoincareAdS.quad, PoincareAdS.spaceSq, PoincareAdS.squares, asAmbient,
    Fin.sum_univ_succ]
  linarith

theorem radial_direction (v : ℍ) : ∃ x : Sphere, v = ‖v‖ • (x:ℍ) := by
  by_cases h : v = 0
  · exact ⟨1, by simp [h]⟩
  have n := norm_ne_zero_iff.mpr h
  exact ⟨⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ n]⟩, (smul_inv_smul₀ n v).symm⟩

theorem cover (u : Slice) : ∃ r x, point r x = u := by
  have t := u.pos
  have h : 0 < 1+u.time := by positivity
  let r : Radius := ⟨‖u.vec‖/(1+u.time), by positivity, (div_lt_one h).mpr (by linarith [u.large])⟩
  have f : r.factor = 2/(1+u.time) := by
    change 1-(‖u.vec‖/(1+u.time))^2 = _
    field_simp
    nlinarith [u.unit]
  have s : r.scale = ‖u.vec‖ := by
    rw [Radius.scale,f]
    change 2*(‖u.vec‖/(1+u.time))/(2/(1+u.time)) = _
    field_simp
  obtain ⟨x,hx⟩ := radial_direction u.vec
  refine ⟨r,x,?_⟩
  apply (Rapidity.pairing_eq_one _ _).mp
  have a : (point r x).time = u.time := by
    change (1+r.r^2)/r.factor = _
    rw [show 1+r.r^2 = 2-r.factor by unfold Radius.factor; ring, f]
    field_simp
    ring
  have b : (point r x).vec = u.vec := by
    change r.scale • (x:ℍ) = _
    rw [s]
    exact hx.symm
  rw [Rapidity.pairing, a,b,real_inner_self_eq_norm_sq, ← sq,u.unit]

theorem point_pairing (r s : Radius) (x y : Sphere) :
    (point r x).pairing (point s y) = 2*base r s x y - 1 := by
  have hr := r.factor_pos
  have hs := s.factor_pos
  simp only [Rapidity.pairing, point, real_inner_smul_left, real_inner_smul_right, Radius.scale,
    base, cosine]
  field_simp
  unfold Radius.factor
  ring

theorem cosh_slice (r s : Radius) (x y : Sphere) :
    cosh (dist (point r x) (point s y)) = 2*base r s x y - 1 :=
  (Rapidity.cosh_dist _ _).trans (point_pairing _ _ _ _)

def recover (d : ℕ) (P : ℝ) := arcosh (2*(P⁻¹ ^ (1/(2*(d:ℝ))))-1)

theorem root_law {b : ℝ} (hb : 0 ≤ b) {d : ℕ} (hd : 0 < d) :
    (law d b)⁻¹ ^ (1/(2*(d:ℝ))) = b := by
  rw [law,inv_inv, ← Real.rpow_natCast_mul hb]
  push_cast
  rw [mul_one_div_cancel (by positivity), Real.rpow_one]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Model.slice_probability (B : Model H) (p : ℕ) (r s : Radius) (x y : Sphere) :
    B.compareAt p r s x y = law (p+2) ((1 + cosh (dist (point r x) (point s y)))/2) := by
  rw [B.born_real,cosh_slice]
  congr 1
  ring

theorem Model.reconstruct (B : Model H) (p : ℕ) (r s : Radius) (x y : Sphere) :
    recover (p+2) (B.compareAt p r s x y) = dist (point r x) (point s y) := by
  rw [recover, B.born_real, root_law (zero_le_one.trans (base_ge _ _ _ _)) (by omega),
    ← cosh_slice, arcosh_cosh dist_nonneg]

end
end Theory.Cylinder

