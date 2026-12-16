import FromAxioms.GalileanKinematics

/-!
# Spin transport at small inverse light speed

The boost taking a rest momentum to a moving one depends only on
their ratio. Thus the Wigner rotation for the shell of mass parameter
mc can be computed on the fixed shell of parameter m. This gives a
continuous formula including the limit, where the rotation is trivial.
-/

namespace FromAxioms.GalileanSpin

open Wigner Matrix GalileanKinematics
noncomputable section

variable {m c : ℝ}

private theorem boost_scale (hc : 0 < c) (m : ℝ) (p : Fin 4 → ℝ) :
    boost (m*c) (c • p) = boost m p := by
  have lin (x : ℝ) : c*x/(m*c) = x/m := by
    rw [mul_comm m c, mul_div_mul_left _ _ hc.ne']
  have quad (x y : ℝ) :
      c*x*(c*y)/(m*c*(c*p 0 + m*c)) = x*y/(m*(p 0 + m)) := by
    rw [show c*x*(c*y) = c^2*(x*y) by ring,
        show m*c*(c*p 0 + m*c) = c^2*(m*(p 0 + m)) by ring,
        mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]
  simp only [boost, Pi.smul_apply, smul_eq_mul, lin, quad]

private theorem shell_scale (hm : 0 < m) (hc : 0 < c) (p : Momentum) :
    (shellPoint (mul_pos hm hc) p).momentum =
      c • (shellPoint hm (c⁻¹ • p)).momentum := by
  funext i
  fin_cases i <;> simp [shellPoint, energy_scaled hm hc, scaled, hc.ne']

def turn (hm : 0 < m) (q : ℝ) (u p : Momentum) : Rot :=
  wignerRotation hm (frame q u) ((frame q u)⁻¹ • shellPoint hm (q • p))

theorem turn_zero (hm : 0 < m) (u p : Momentum) : turn hm 0 u p = 1 := by
  rw [turn, frame_zero, wignerRotation, wignerElement_one, map_one]

private theorem rotation_matrix (hm : 0 < m) (Λ : timeKeeping) (p : Shell m) :
    (wignerRotation hm Λ (Λ⁻¹ • p) : Matrix (Fin 3) (Fin 3) ℝ) =
      spaceBlock (frameInv (boost m p.momentum) * toMatrix Λ *
        boost m (toMatrix Λ⁻¹ *ᵥ p.momentum)) := by
  rw [← spaceBlock_embed (wignerRotation hm Λ (Λ⁻¹ • p)), embed_wignerRotation,
    ← smul_momentum, smul_inv_smul, (boost_isFrame hm p.on_shell p.energy_pos).inv_eq]
  rfl

theorem turn_exact (hm : 0 < m) (hc : 0 < c) (u p : Momentum) :
    wignerRotation (mul_pos hm hc) (frame c⁻¹ u)
      ((frame c⁻¹ u)⁻¹ • shellPoint (mul_pos hm hc) p) = turn hm c⁻¹ u p := by
  apply Subtype.ext
  rw [turn, rotation_matrix, rotation_matrix, shell_scale hm hc, mulVec_smul,
    boost_scale hc, boost_scale hc]

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} {p : X → Momentum}

private theorem continuous_boost (hm : 0 < m) {w : X → Fin 4 → ℝ}
    (hw : Continuous w) (he : ∀ x, 0 < w x 0) :
    Continuous (fun x => boost m (w x)) := by
  have d : ∀ x, m * (w x 0 + m) ≠ 0 := fun x => (mul_pos hm (add_pos (he x) hm)).ne'
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [boost] <;> fun_prop (disch := exact d _)

private theorem continuous_point (hm : 0 < m) (hp : Continuous p) :
    Continuous (fun x => (shellPoint hm (p x)).momentum) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shellPoint,energyOf] <;> fun_prop

private theorem continuous_frame (hr : Continuous r) (u : Momentum) :
    Continuous (fun x => toMatrix (frame (r x) u)) :=
  continuous_boost zero_lt_one (continuous_point zero_lt_one (hr.smul continuous_const))
    (fun _ => (shellPoint zero_lt_one _).energy_pos)

theorem continuous_turn (hm : 0 < m) (u : Momentum) (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => turn hm (r x) u (p x)) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (turn hm (r x) u (p x) : Matrix (Fin 3) (Fin 3) ℝ))
  simp only [turn, rotation_matrix]
  simp only [frame_inv]
  have h := continuous_point hm (hr.smul hp)
  have h₁ := continuous_boost hm h (fun _ => (shellPoint hm _).energy_pos)
  have h₂ := continuous_boost hm ((continuous_frame hr (-u)).matrix_mulVec h)
    (fun x => (frame (r x) (-u) • shellPoint hm (r x • p x)).energy_pos)
  have h₃ := (((continuous_const (y := Gauge.metric)).matrix_mul h₁.matrix_transpose).matrix_mul
      (continuous_const (y := Gauge.metric))).matrix_mul (continuous_frame hr u) |>.matrix_mul h₂
  apply continuous_matrix
  intro i j
  have hi := h₃.matrix_elem i.succ j.succ
  fin_cases i <;> fin_cases j <;> exact hi

end
end FromAxioms.GalileanSpin
