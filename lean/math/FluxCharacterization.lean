import math.FluxHole

/-!
# Two circles at prescribed area, dipole and angular momentum

These data determine every displaced annulus up to a planar
rotation. The representation does not require a coordinate choice
for the direction of displacement.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory

def Circular (s a : ℝ) (f : ℂ → ℝ) : Prop :=
  (∃ (R : ℝ) (c b : ℂ), 0 < R ∧ dist b c + Real.sqrt s < R ∧
    f = disk c R - disk b (Real.sqrt s)) ∧
  (∫ z, f z) = Real.pi ∧ dipole f = 0 ∧ charge s f = a

variable {R s a : ℝ} {p c b : ℂ} {f : ℂ → ℝ}

theorem radius_unique (hs : 0 < s) (hr : 0 < R)
    (h : (∫ z, (disk c R - disk b (Real.sqrt s)) z) = Real.pi) :
    R = outer s := by
  rw [integral_sub' (disk_integrable _ _) (disk_integrable _ _),area _ hr.le,
    area _ (Real.sqrt_nonneg _),Real.sq_sqrt hs.le] at h
  apply (sq_eq_sq₀ hr.le (outer_pos hs.le).le).mp
  rw [outer_sq hs.le]
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith

theorem center_unique (hs : 0 < s)
    (h : dipole (disk c (outer s) - disk b (Real.sqrt s)) = 0) :
    c = shift s ((outer s)⁻¹ • b) := by
  have v := outer_pos hs.le
  rw [dipole_sub,disk_dipole _ v,disk_dipole _ (Real.sqrt_pos.mpr hs),Real.sq_sqrt hs.le,
    sub_eq_zero] at h
  have e : Real.pi * outer s ^ 2 ≠ 0 := by positivity
  apply smul_right_injective (M := ℂ) e
  dsimp only
  rw [h,shift,smul_smul,smul_smul]
  congr 1
  field_simp

theorem circular_iff (hs : 0 < s) :
    Circular s a f ↔ ∃ p : ℂ, f = hole s p ∧ 1-‖p‖^2 = a ∧
      dist (spot s p) (shift s p) + Real.sqrt s < outer s := by
  constructor
  · rintro ⟨⟨R,c,b,hr,t,rfl⟩,m,d,g⟩
    obtain rfl := radius_unique hs hr m
    have e := center_unique hs d
    let p := (outer s)⁻¹ • b
    have k : spot s p = b := smul_inv_smul₀ (outer_pos hs.le).ne' _
    have x : disk c (outer s) - disk b (Real.sqrt s) = hole s p := by
      unfold hole
      rw [k,e]
    rw [x,hole_charge hs] at g
    exact ⟨p,x,g,by rw [k,← e]; exact t⟩
  rintro ⟨p,rfl,rfl,t⟩
  exact ⟨⟨outer s,shift s p,spot s p,outer_pos hs.le,t,rfl⟩,
    hole_area hs.le p,centered hs p,hole_charge hs p⟩

theorem Circular.binary (hs : 0 < s) (h : Circular s a f) (z : ℂ) : f z = 0 ∨ f z = 1 := by
  obtain ⟨p,rfl,_,t⟩ := (circular_iff hs).mp h
  exact Flux.binary t z

theorem Circular.field (hs : 0 < s) (h : Circular s a f) :
    Equations (signed (surface f)) (first f) (second f) := by
  obtain ⟨p,rfl,_⟩ := (circular_iff hs).mp h
  exact Flux.field _ _

end
end Theory.Droplet.Flux
