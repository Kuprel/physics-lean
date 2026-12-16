import FromAxioms.Wigner

/-!
# Contraction of the massive shell

Write q = 1/c and keep the momentum p and proper velocity u fixed.
The physical velocity is u / √(1 + q²|u|²). In (E/c,p) coordinates
the mass parameter of the shell is mc. Rescaling the energy and
rationalizing the kinetic term give formulas continuous at q = 0.
-/

namespace FromAxioms.GalileanKinematics

open Matrix Wigner
noncomputable section

abbrev Momentum := Fin 3 → ℝ
abbrev Rot := orthogonalGroup (Fin 3) ℝ

variable {m c : ℝ}

/-- Total energy divided by c². -/
def scaled (m q : ℝ) (p : Momentum) : ℝ := energyOf m (q • p)

theorem scaled_pos (hm : 0 < m) (q : ℝ) (p : Momentum) : 0 < scaled m q p :=
  energyOf_pos hm _

theorem scaled_sq (m q : ℝ) (p : Momentum) :
    scaled m q p ^ 2 = m ^ 2 + q ^ 2 * (p ⬝ᵥ p) := by
  rw [scaled, energyOf_sq]
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]
  ring

@[simp] theorem scaled_zero (hm : 0 < m) (p : Momentum) : scaled m 0 p = m := by
  simp [scaled, energyOf, Real.sqrt_sq hm.le]

theorem energy_scaled (hm : 0 < m) (hc : 0 < c) (p : Momentum) :
    energyOf (m*c) p = c * scaled m c⁻¹ p := by
  apply (sq_eq_sq₀ (energyOf_pos (mul_pos hm hc) p).le (mul_pos hc (scaled_pos hm _ _)).le).mp
  rw [energyOf_sq, mul_pow c, scaled_sq]
  simp only [dotProduct, Fin.sum_univ_three]
  field_simp

def kinetic (m q : ℝ) (p : Momentum) := (p ⬝ᵥ p) / (scaled m q p + m)

theorem kinetic_exact (hm : 0 < m) (hc : 0 < c) (p : Momentum) :
    c * energyOf (m*c) p - m * c^2 = kinetic m c⁻¹ p := by
  rw [energy_scaled hm hc, kinetic, eq_div_iff (add_pos (scaled_pos hm _ _) hm).ne']
  calc
    _ = c^2 * (scaled m c⁻¹ p ^ 2 - m^2) := by ring
    _ = _ := by rw [scaled_sq]; field_simp; ring

def frame (q : ℝ) (u : Momentum) : timeKeeping :=
  boostFrame zero_lt_one (shellPoint zero_lt_one (q • u))

theorem frame_matrix (q : ℝ) (u : Momentum) : toMatrix (frame q u) =
    boost 1 ![scaled 1 q u, q*u 0, q*u 1, q*u 2] := rfl

@[simp] theorem frame_zero (u : Momentum) : frame 0 u = 1 := by
  apply toMatrix_injective
  rw [frame_matrix, scaled_zero zero_lt_one]
  simp only [zero_mul]
  exact boost_at_rest one_ne_zero

theorem frame_inv (q : ℝ) (u : Momentum) : (frame q u)⁻¹ = frame q (-u) := by
  apply toMatrix_injective
  rw [toMatrix_inv, (isFrame_toMatrix _).inv_eq, frame_matrix, frame_matrix]
  have e : scaled 1 q (-u) = scaled 1 q u := by simp [scaled,energyOf]
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [frameInv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;>
    simp [boost, Gauge.metric] <;> ring

/-- Spatial momentum in the inverse frame, extended to q = 0. -/
def pull (m q : ℝ) (u p : Momentum) : Momentum :=
  p + (q^2 * (u ⬝ᵥ p) / (scaled 1 q u + 1) - scaled m q p) • u

theorem pull_zero (hm : 0 < m) (u p : Momentum) :
    pull m 0 u p = p - m • u := by simp [pull,scaled_zero hm,sub_eq_add_neg]

theorem pull_shell (hm : 0 < m) (hc : 0 < c) (u p : Momentum) :
    shellFlow (mul_pos hm hc) (frame c⁻¹ u)⁻¹ p = pull m c⁻¹ u p := by
  have hn := (add_pos (scaled_pos zero_lt_one c⁻¹ u) zero_lt_one).ne'
  rw [frame_inv, shellFlow, smul_momentum, frame_matrix]
  have e : scaled 1 c⁻¹ (-u) = scaled 1 c⁻¹ u := by simp [scaled,energyOf]
  rw [e]
  funext i
  fin_cases i <;> simp [spatial, mulVec_apply4, boost, shellPoint, pull, energy_scaled hm hc,
    dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

theorem inverse_point (hm : 0 < m) (hc : 0 < c) (u p : Momentum) :
    (frame c⁻¹ u)⁻¹ • shellPoint (mul_pos hm hc) p =
      shellPoint (mul_pos hm hc) (pull m c⁻¹ u p) := by
  rw [← shellPoint_shellFlow, pull_shell hm hc]

theorem undo (hm : 0 < m) (q : ℝ) (u p : Momentum) :
    pull m q (-u) (pull m q u p) = p := by
  have pos (c : ℝ) (hc : 0 < c) : pull m c⁻¹ (-u) (pull m c⁻¹ u p) = p := by
    apply (shellEquiv (mul_pos hm hc)).symm.injective
    change shellPoint (mul_pos hm hc) _ = shellPoint (mul_pos hm hc) _
    rw [← inverse_point hm hc, ← inverse_point hm hc, ← frame_inv, inv_inv, smul_inv_smul]
  have even (v x : Momentum) : pull m (-q) v x = pull m q v x := by
    simp [pull, scaled, energyOf]
  rcases lt_trichotomy q 0 with h|h|h
  · rw [← even, ← even]
    simpa only [inv_inv] using pos (-q)⁻¹ (inv_pos.mpr (neg_pos.mpr h))
  · simp [h, pull_zero hm]
  · simpa only [inv_inv] using pos q⁻¹ (inv_pos.mpr h)

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} {p : X → Momentum}

theorem continuous_scaled (m : ℝ) (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => scaled m (r x) (p x)) := by
  unfold scaled energyOf
  fun_prop

theorem continuous_pull (m : ℝ) (u : Momentum) (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => pull m (r x) u (p x)) := by
  have hd : Continuous (fun x => u ⬝ᵥ p x) := by unfold dotProduct; fun_prop
  exact hp.add ((((hr.pow 2).mul hd).div
    ((continuous_scaled 1 hr (continuous_const (y := u))).add continuous_const)
    (fun _ => (add_pos (scaled_pos zero_lt_one _ _) zero_lt_one).ne')).sub
      (continuous_scaled m hr hp) |>.smul continuous_const)

theorem continuous_kinetic (hm : 0 < m) (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => kinetic m (r x) (p x)) := by
  have hd : Continuous (fun x => p x ⬝ᵥ p x) := by unfold dotProduct; fun_prop
  exact hd.div ((continuous_scaled m hr hp).add continuous_const)
    (fun _ => (add_pos (scaled_pos hm _ _) hm).ne')

end
end FromAxioms.GalileanKinematics
