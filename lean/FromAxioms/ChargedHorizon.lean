import FromAxioms.Thermal

/-!
# Charged horizons and the first law on the Kerr–Newman family

Use the Reissner–Nordström lapse and electrostatic gauge that vanishes at
infinity, with G = c = 1. The two roots refer to the horizon polynomial.
At Q = 0 only the positive root is a regular horizon.

The variation formulas below reinstate G and use c = k_B = 1. They concern
the explicit stationary family and do not assert a uniqueness theorem.
-/
namespace FromAxioms.ChargedHorizon
open Real Filter Topology
noncomputable section

def outer (M Q : ℝ) := M + √(M^2 - Q^2)
def inner (M Q : ℝ) := M - √(M^2 - Q^2)
def lapse (M Q r : ℝ) := (r^2 - 2*M*r + Q^2) / r^2
def potential (Q r : ℝ) := Q / r

theorem roots {M Q : ℝ} (hq : |Q| ≤ M) (r : ℝ) :
    r^2 - 2*M*r + Q^2 = 0 ↔ r = outer M Q ∨ r = inner M Q := by
  have hm := (abs_nonneg Q).trans hq
  have hs := Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (hq.trans_eq (abs_of_nonneg hm).symm)))
  have e : r^2 - 2*M*r + Q^2 = (r - outer M Q) * (r - inner M Q) := by
    unfold outer inner
    nlinarith only [hs]
  rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem extremal {M Q : ℝ} (hq : |Q| ≤ M) :
    outer M Q = inner M Q ↔ M = |Q| := by
  have hm := (abs_nonneg Q).trans hq
  have hs := Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (hq.trans_eq (abs_of_nonneg hm).symm)))
  unfold outer inner
  constructor
  · intro e
    have z : √(M^2 - Q^2) = 0 := by linarith
    rw [z] at hs
    nlinarith [sq_abs Q,abs_nonneg Q]
  · intro e
    rw [e,sq_abs,sub_self,Real.sqrt_zero,add_zero,sub_zero]

theorem horizon {M Q : ℝ} (hm : 0 < M) (hq : |Q| ≤ M) :
    let r := outer M Q
    lapse M Q r = 0 ∧ deriv (lapse M Q) r / 2 = (r - inner M Q) / (2*r^2) ∧
    potential Q r = Q / r ∧ Tendsto (potential Q) atTop (𝓝 0) ∧
    HasDerivAt (potential Q) (-Q / r^2) r := by
  intro r
  have hr : 0 < r := by unfold r outer; positivity
  have e : r^2 - 2*M*r + Q^2 = 0 := (roots hq r).mpr (.inl rfl)
  have dr := hasDerivAt_id' r
  have hd := ((((dr.pow 2).sub (dr.const_mul (2*M))).add_const (Q^2)).div
    (dr.pow 2) (by exact pow_ne_zero 2 hr.ne')).deriv
  change deriv (lapse M Q) r = _ at hd
  refine ⟨by rw [lapse,e,zero_div], ?_, rfl, tendsto_id.const_div_atTop Q, ?_⟩
  · rw [hd]
    simp only [Pi.pow_apply,Pi.sub_apply,e]
    have sum : r + inner M Q = 2*M := by unfold r outer inner; ring
    rw [← sum]
    field_simp
    ring
  · refine ((hasDerivAt_const r Q).div dr hr.ne').congr_deriv ?_
    simp

def mass (G r a q : ℝ) := (r^2 + a^2 + G*q^2) / (2*G*r)
def area (r a : ℝ) := 4*π*(r^2+a^2)
def gravity (G r a q : ℝ) := (r-G*mass G r a q)/(r^2+a^2)
def omega (r a : ℝ) := a/(r^2+a^2)
def phi (r a q : ℝ) := q*r/(r^2+a^2)
def temperature (G h r a q : ℝ) := h * gravity G r a q / (2*π)

theorem schwarzschild {G h M : ℝ} (hg : 0 < G) (hm : 0 < M) :
    mass G (2*G*M) 0 0 = M ∧
    temperature G h (2*G*M) 0 0 = h / (8*π*G*M) ∧
    area (2*G*M) 0 = 16*π*G^2*M^2 := by
  unfold temperature gravity mass area
  constructor
  · field_simp
    ring
  constructor
  · simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero]
    field_simp
    ring
  · ring

/-- Differentiating the horizon mass formula, with J = a M. -/
theorem first_law {G : ℝ} (hg : 0 < G) {r a q : ℝ → ℝ} {t : ℝ}
    (hr : 0 < r t) (dr : DifferentiableAt ℝ r t)
    (da : DifferentiableAt ℝ a t) (dq : DifferentiableAt ℝ q t) :
    deriv (fun s => mass G (r s) (a s) (q s)) t =
      gravity G (r t) (a t) (q t) * deriv (fun s => area (r s) (a s)) t / (8*π*G) +
      omega (r t) (a t) * deriv (fun s => a s * mass G (r s) (a s) (q s)) t +
      phi (r t) (a t) (q t) * deriv q t := by
  have dd := (dr.hasDerivAt.pow 2).add (da.hasDerivAt.pow 2)
  have dm := (dd.add ((dq.hasDerivAt.pow 2).const_mul G)).div
    (dr.hasDerivAt.const_mul (2*G)) (show 2*G*r t ≠ 0 by positivity)
  have dj := da.hasDerivAt.mul dm
  have ds := dd.const_mul (4*π)
  unfold gravity omega phi mass area
  erw [dj.deriv, dm.deriv, ds.deriv]
  simp only [Pi.pow_apply, Pi.add_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hd : 0 < r t ^ 2 + a t ^ 2 := by positivity
  field_simp
  ring

/-- Along any smooth nonextremal family, the thermodynamic first law at
Hawking temperature determines the entropy up to a single additive constant. -/
theorem entropy {G h : ℝ} (hg : 0 < G) (hh : 0 < h) {r a q S : ℝ → ℝ}
    (hr : ∀ t, 0 < r t) (dr : Differentiable ℝ r)
    (da : Differentiable ℝ a) (dq : Differentiable ℝ q) (dS : Differentiable ℝ S)
    (reg : ∀ t, gravity G (r t) (a t) (q t) ≠ 0)
    (law : ∀ t, deriv (fun s => mass G (r s) (a s) (q s)) t =
      temperature G h (r t) (a t) (q t) * deriv S t +
      omega (r t) (a t) * deriv (fun s => a s * mass G (r s) (a s) (q s)) t +
      phi (r t) (a t) (q t) * deriv q t) :
    ∃ C, ∀ t, S t = area (r t) (a t) / (4*G*h) + C := by
  let A := fun s => area (r s) (a s)
  let f := fun s => S s - A s / (4*G*h)
  have df (t : ℝ) : HasDerivAt f 0 t := by
    have dA : DifferentiableAt ℝ A t :=
      (((dr t).pow 2).add ((da t).pow 2)).const_mul _
    refine ((dS t).hasDerivAt.sub (dA.hasDerivAt.div_const (4*G*h))).congr_deriv ?_
    have e := (law t).symm.trans (first_law hg (hr t) (dr t) (da t) (dq t))
    have e' := add_right_cancel (add_right_cancel e)
    unfold temperature at e'
    change _ = gravity G (r t) (a t) (q t) * deriv A t / (8*π*G) at e'
    have hk := reg t
    field_simp at e' ⊢
    linarith
  exact ⟨f 0,fun t => sub_eq_iff_eq_add'.mp (is_const_of_deriv_eq_zero
    (fun s => (df s).differentiableAt) (fun s => (df s).deriv) t 0)⟩

end
end FromAxioms.ChargedHorizon
