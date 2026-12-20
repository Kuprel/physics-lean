import math.LatitudeModes
import math.AdSBasis

/-!
# Completeness in the separated latitude variable

The volume is proportional to (1-y)^(h-1) dy. Absorb its square
root into the harmonics to use ordinary L² on the unit interval.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open Set AdSNormal MeasureTheory Filter

def latitudeVolume (h y : ℝ) := (1-y)^(h-1)

theorem latitude_weight (h m l : ℝ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    latitudeVolume h y * powers (m/2) (l/2) y ^ 2 = weight (m+1) (l+h) y := by
  have a := hy.1
  have b := sub_pos.mpr hy.2
  rw [latitudeVolume,powers,weight,powers,mul_pow,← Real.rpow_mul_natCast a.le,
    ← Real.rpow_mul_natCast b.le,mul_left_comm,← Real.rpow_add b]
  push_cast
  ring_nf

theorem latitude_density (h m l : ℝ) (j : ℕ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    Real.sqrt (latitudeVolume h y) * angular h m l j y =
      root (m+1) (l+h) y * poly (m+1) (l+h) j y := by
  have e : 0 < latitudeVolume h y := Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _
  rw [angular,root,← latitude_weight h m l hy,Real.sqrt_mul e.le,
    Real.sqrt_sq (powers_pos _ _ hy).le,mul_assoc]

variable {h m l : ℝ} (hb : 0 < m+1) (ha : 0 < l+h)

theorem latitude_vector (j : ℕ) :
    ⇑(vector hb ha j) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun y => (↑(Real.sqrt (latitudeVolume h y) * angular h m l j y) : ℂ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,vector_ae hb ha j] with y hy e
  rw [e,latitude_density _ _ _ _ hy]

include ha hb in
theorem latitude_int (j : ℕ) :
    IntegrableOn (fun y => latitudeVolume h y * angular h m l j y ^ 2) (Ioo 0 1) := by
  apply (weighted_int hb ha ((poly_smooth (m+1) (l+h) j).continuous.pow 2)).congr_fun _ measurableSet_Ioo
  intro y hy
  change weight (m+1) (l+h) y * poly (m+1) (l+h) j y ^ 2 =
    latitudeVolume h y * angular h m l j y ^ 2
  rw [angular,mul_pow,← mul_assoc,latitude_weight _ _ _ hy]

theorem latitude_total (w : radialSpace) (e : ∀ j, inner ℂ (vector hb ha j) w = 0) : w = 0 :=
  vector_total hb ha w e

end
end Theory.KaluzaKlein
