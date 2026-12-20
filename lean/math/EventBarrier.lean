import math.EventOrbit

/-!
# Derivation of the critical light cone from the radial first integral

A direction belongs to the closed shadow when the outward radial
component is nonnegative and no point between the horizon and the
station forbids a real radial velocity. Equality at the barrier gives
the limiting circle. This is a geometric optics criterion.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Real Set

def barrier (m r : ℝ) := Orbit.lapse m r / r^2

theorem gap {m r : ℝ} (hr : 0 < r) :
    1 - 27*m^2*barrier m r = (r-3*m)^2*(r+6*m)/r^3 := by
  rw [barrier,Orbit.lapse]
  field_simp
  ring

theorem critical {m : ℝ} (hm : 0 < m) :
    27*m^2*barrier m (3*m) = 1 := by
  have h := gap (m := m) (show 0 < 3*m by positivity)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] at h
  exact (sub_eq_zero.mp h).symm

theorem maximum {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    27*m^2*barrier m r ≤ 1 ∧ (27*m^2*barrier m r = 1 ↔ r = 3*m) := by
  have e := gap (m := m) hr
  have h : 0 < r + 6*m := by positivity
  refine ⟨sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ (r-3*m)^2*(r+6*m)/r^3)),?_⟩
  rw [eq_comm,← sub_eq_zero,e]
  simp [div_eq_zero_iff,h.ne',hr.ne',sub_eq_zero]

namespace Circle
variable (C : Circle)

def allowed (E₂ L₂ : ℝ) : Prop :=
  ∀ s ∈ Icc (2*C.m) C.r, L₂ * barrier C.m s ≤ E₂

theorem allowed_iff {E₂ L₂ : ℝ} (hl : 0 ≤ L₂) :
    C.allowed E₂ L₂ ↔ L₂ ≤ 27*C.m^2*E₂ := by
  have hm := C.hm
  have hn : 0 < 27*C.m^2 := by positivity
  constructor
  · intro h
    have a := h (3*C.m) ⟨by linarith,C.outside.le⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left a hn.le)
    rw [mul_left_comm,critical hm,mul_one]
  · intro h s hs
    apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm]
    exact (mul_le_of_le_one_right hl (maximum (r := s) hm (by linarith [hs.1])).1).trans h

theorem radial_iff (E L : ℝ) :
    (∀ s ∈ Icc (2*C.m) C.r, ∃ v : ℝ, v^2 + Orbit.potential C.m 0 L s = E^2) ↔
      L^2 ≤ 27*C.m^2*E^2 := by
  rw [← C.allowed_iff (sq_nonneg L)]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  have e : Orbit.potential C.m 0 L s = L^2 * barrier C.m s := by
    rw [Orbit.potential,barrier]
    ring
  rw [e]
  constructor
  · rintro ⟨v,hv⟩
    exact hv ▸ le_add_of_nonneg_left (sq_nonneg v)
  · intro h
    exact ⟨_,by rw [sq_sqrt (sub_nonneg.mpr h),sub_add_cancel]⟩

/-- The squared sine of the static cap radius from the barrier height. -/
def fraction := 27*C.u^2*C.f

theorem fraction_pos : 0 < C.fraction := by
  have a := C.hu
  have b := C.hf
  unfold fraction
  positivity

theorem fraction_norm : C.fraction = 27*C.m^2*barrier C.m C.r := by
  rw [fraction,u,f,barrier]
  ring

theorem fraction_lt : C.fraction < 1 := by
  rw [fraction_norm]
  obtain ⟨l,h⟩ := maximum C.hm C.hr
  exact lt_of_le_of_ne l (mt h.mp C.outside.ne')

theorem fraction_eq : C.fraction = (1 - C.z)^2 * (1 + 2*C.z) := by
  rw [fraction,f_eq,z]
  ring

def edge := √(1-C.fraction)
theorem edge_pos : 0 < C.edge := sqrt_pos.mpr (sub_pos.mpr C.fraction_lt)
theorem edge_sq : C.edge^2 = 1-C.fraction := sq_sqrt (sub_nonneg.mpr C.fraction_lt.le)

end Circle
end
end Theory.EventGeometry.Orbital
