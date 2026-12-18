import math.RadiationAction

/-!
# Separating the gravitational polarizations from electromagnetic focusing

The transverse components of the full curvature of the coupled solution
resolve its two freely specified gravitational profiles. The trace gives
the intensity times the coupling. The relative angle of the two electric
components is invisible to these curvature measurements.
-/

namespace Theory.EinsteinGeometry.Wave
noncomputable section
open Curvature Matrix

def axis (t : ℝ) : Fin 4 → ℝ := ![t,0,0,0]

/-- Transverse tidal operator evaluated on the central ray. -/
def tides (W : Wave (SmoothFn 4)) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => point (axis t)
    (curvature W.δ W.patch.connection i.succ.succ 0 j.succ.succ 0)

variable (a b p q : Profile) (κ : ℝ)

def power (t : ℝ) := (a.fn t)^2 + (b.fn t)^2

theorem power_nonneg (t : ℝ) : 0 ≤ power a b t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem value_axis (v : Profile) (t : ℝ) :
    point (axis t) (v.field 0) = v.fn t := rfl

@[simp] theorem two_axis (t : ℝ) : point (axis t) 2 = 2 := rfl

theorem tidal_apply (i j : Fin 2) (t : ℝ) :
    tides (coupled a b p q κ) t i j =
      -point (axis t) (smoothD 4 i.succ.succ (smoothD 4 j.succ.succ (shape p q))) +
      if i = j then κ * power a b t / 2 else 0 := by
  let W := coupled a b p q κ
  have hi : i.succ.succ = 2 ∨ i.succ.succ = 3 := by fin_cases i <;> decide
  have hj : j.succ.succ = 2 ∨ j.succ.succ = 3 := by fin_cases j <;> decide
  change point (axis t) (curvature W.patch.δ W.patch.connection _ 0 _ 0) = _
  rw [W.transverse_curvature _ _ hi hj]
  simp only [W,coupled,map_sub,Derivation.map_smul,radial_hessian a b _ _ hi hj,
    Fin.succ_inj,map_neg,map_smul]
  split <;> simp [intensity,power]
  ring

theorem tidal_formula (t : ℝ) :
    tides (coupled a b p q κ) t =
      !![κ * power a b t / 2 - 2 * p.fn t,-(2 * q.fn t);
         -(2 * q.fn t),κ * power a b t / 2 + 2 * p.fn t] := by
  have h := smoothD_commuting 4 3 2 (shape p q)
  ext i j
  rw [tidal_apply]
  have two (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;>
    simp [h,second_x,second_y,mixed] <;> ring

theorem tidal_trace (t : ℝ) :
    (tides (coupled a b p q κ) t).trace = κ * power a b t := by
  rw [tidal_formula]
  simp [trace, Fin.sum_univ_two]

theorem tidal_recovery (t : ℝ) :
    let K := tides (coupled a b p q κ) t
    (K 1 1 - K 0 0) / 4 = p.fn t ∧ -(K 0 1) / 2 = q.fn t ∧
    K.trace = κ * power a b t := by
  refine ⟨?_,?_,tidal_trace a b p q κ t⟩ <;>
    simp [tidal_formula]
  ring

/-- This equivalence includes the degenerate case of zero coupling. -/
theorem tides_eq_iff (c d r s : Profile) (k : ℝ) :
    tides (coupled a b p q κ) = tides (coupled c d r s k) ↔
      (∀ t, p.fn t = r.fn t) ∧ (∀ t, q.fn t = s.fn t) ∧
      ∀ t, κ * power a b t = k * power c d t := by
  constructor
  · intro h
    have u (t) := tidal_recovery a b p q κ t
    have v (t) := tidal_recovery c d r s k t
    rw [h] at u
    exact ⟨fun t => (u t).1.symm.trans (v t).1,
      fun t => (u t).2.1.symm.trans (v t).2.1, fun t => (u t).2.2.symm.trans (v t).2.2⟩
  · rintro ⟨hp,hq,he⟩
    funext t
    rw [tidal_formula,tidal_formula,hp,hq,he]

theorem coupled_flat (hk : κ ≠ 0) :
    (coupled a b p q κ).patch.Riem = 0 ↔
      (∀ t, a.fn t = 0) ∧ (∀ t, b.fn t = 0) ∧ (∀ t, p.fn t = 0) ∧ (∀ t, q.fn t = 0) := by
  constructor
  · intro h
    have hz : tides (coupled a b p q κ) = 0 := by
      let W := coupled a b p q κ
      funext t
      ext i j
      change point (axis t) (curvature W.patch.δ W.patch.connection _ 0 _ 0) = 0
      rw [W.patch.riemann_recovery]
      simp [W,h]
    have u (t) := tidal_recovery a b p q κ t
    simp only [hz,Pi.zero_apply,Matrix.zero_apply,sub_self,zero_div,neg_zero,
      Matrix.trace_zero,eq_comm (a := (0 : ℝ)),mul_eq_zero,hk,false_or] at u
    have v (t) : a.fn t = 0 ∧ b.fn t = 0 := by
      have ht : (a.fn t)^2 + (b.fn t)^2 = 0 := (u t).2.2
      constructor <;> nlinarith [sq_nonneg (a.fn t), sq_nonneg (b.fn t)]
    exact ⟨fun t => (v t).1,fun t => (v t).2,fun t => (u t).1,fun t => (u t).2.1⟩
  · rintro ⟨ha,hb,hp,hq⟩
    have he : coupled a b p q κ = plane p q := by
      have ea := (a.field_zero (n := 4) 0).mpr ha
      have eb := (b.field_zero (n := 4) 0).mpr hb
      simp [coupled,plane,radial,intensity,ea,eb]
    rw [he,flat_iff]
    exact ⟨hp,hq⟩

end
end Theory.EinsteinGeometry.Wave
