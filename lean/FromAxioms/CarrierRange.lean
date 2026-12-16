import FromAxioms.Forces

/-!
# A range test for one exchanged mode

Outside a static spherical source, take the linear radial equation for
one pole with nonnegative mass. A nonzero inverse-distance tail rules
out every positive mass. This argument makes no reference to spin.
-/

namespace FromAxioms.CarrierRange

open Filter Topology
noncomputable section

structure Mode where
  mass : ℝ
  nonnegative : 0 ≤ mass
  potential : ℝ → ℝ
  slope : ℝ → ℝ
  curvature : ℝ → ℝ
  first : ∀ r, 0 < r → HasDerivAt potential (slope r) r
  second : ∀ r, 0 < r → HasDerivAt slope (curvature r) r
  radial : ∀ r, 0 < r → curvature r + 2 / r * slope r = mass^2 * potential r
  decay : Tendsto potential atTop (𝓝 0)

/-- The coefficient of the inverse-distance tail is measured at infinity. -/
def Tail (M : Mode) (A : ℝ) : Prop := Tendsto (fun r => r * M.potential r) atTop (𝓝 A)

theorem screened (M : Mode) (h : 0 < M.mass) : Tail M 0 := by
  obtain ⟨a,ha⟩ := Forces.decaying_radial_solution h M.potential M.slope M.curvature
    M.first M.second M.radial M.decay
  have t := (Forces.tendsto_exp_neg_mul h).const_mul a
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [ha r hr, Forces.yukawa]
  field_simp

theorem massless {M : Mode} {A : ℝ} (h : Tail M A) (hne : A ≠ 0) : M.mass = 0 :=
  M.nonnegative.eq_or_lt.elim Eq.symm fun hp =>
    (hne (tendsto_nhds_unique h (screened M hp))).elim

/-- Realize the range premise for use in comparisons between spins. -/
def inverseDistance : Mode where
  mass := 0
  nonnegative := le_rfl
  potential := fun r => r⁻¹
  slope := fun r => -(r^2)⁻¹
  curvature := fun r => 2 / r^3
  first r hr := by simpa using (hasDerivAt_inv hr.ne')
  second r hr := by
    apply ((((hasDerivAt_id' r).pow 2).inv (pow_ne_zero _ hr.ne')).neg).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  radial r hr := by field_simp; ring
  decay := tendsto_inv_atTop_zero

theorem inverse_tail : Tail inverseDistance 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (mul_inv_cancel₀ hr.ne').symm

end
end FromAxioms.CarrierRange
