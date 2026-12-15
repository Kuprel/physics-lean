import FromAxioms.TranslationPhases

/-!
# Equivariance of the lifted translations

There can no longer be an undetected phase in the semidirect product
law. Diagonals and the Weyl transformation normalize the chosen boost.
The action of an upper shear preserves a three-step flag. On each
successive quotient the defect is an additive character in the shear
parameter. A half turn or a dilation forces it to vanish.
-/
namespace FromAxioms.TranslationCovariance

open SpinFrame SpinElementary SpinAffine CentralPhases TranslationPhases
open scoped commutatorElement
noncomputable section

variable {U Q : Type*} [Group U] [Group Q] [TopologicalSpace U] [TopologicalSpace Q]
  {D : Extension U Q} (A : Action D)

def Good (g : Spinor) := ∀ v, A.S g * A.lift v * (A.S g)⁻¹ = A.lift (change g v)

theorem compose {g h : Spinor} (hg : Good A g) (hh : Good A h) : Good A (g*h) := by
  intro v
  rw [map_mul, change_mul, ← hg, ← hh]
  group

theorem inverse {g : Spinor} (hg : Good A g) : Good A g⁻¹ := by
  intro v
  have h := hg (change g⁻¹ v)
  rw [← change_mul, mul_inv_cancel, change_one] at h
  rw [map_inv, ← h]
  group

theorem boost_good : Good A boost := by
  intro v
  have he (v : Four) : D.comm (D.π (A.S boost)) (A.T v) = A.lift (change boost v - v) := by
    rw [Action.lift, pre_left]
  rw [Action.lift, D.conj_comm, mul_inv_cancel_right, A.cov, he]
  rw [← map_sub, pre_right]

variable [IsTopologicalGroup U] [T2Space U]

theorem normalizer (a : Spinor) (hn : Good A (a * boost * a⁻¹)) : Good A a := by
  intro v
  rw [Action.lift, D.conj_comm, A.cov]
  let b := a * boost * a⁻¹
  have hb : D.π (A.S b) = D.π (A.S a) * D.π (A.S boost) * (D.π (A.S a))⁻¹ := by
    simp only [b,map_mul,map_inv]
  rw [D.comm_eq hb (A.project _), commutatorElement_def, hn]
  have he : change b (change a (pre v)) = change a v + change a (pre v) := by
    rw [← change_mul, show b * a = a * boost by unfold b; group,
      change_mul, sub_eq_iff_eq_add.mp (pre_right v), map_add]
  rw [he, A.add_lift, mul_inv_cancel_right]

theorem diagonal {t : ℂ} (ht : t ≠ 0) : Good A (H t) := by
  have hn : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply normalizer
  unfold boost
  rw [← H_mul ht hn, mul_comm, H_mul hn ht, mul_inv_cancel_right]
  exact boost_good A

theorem swap_good : Good A swap := by
  apply normalizer
  have e : swap * boost * swap⁻¹ = boost⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    apply mat_injective
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat_mul, swap, boost, W_mat one_ne_zero,
        H_mat (mul_ne_zero two_ne_zero Complex.I_ne_zero),Matrix.mul_apply,
        Fin.sum_univ_two] <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]
  rw [e]
  exact inverse A (boost_good A)

def defect (g : Spinor) (v : Four) :=
  (A.S g * A.lift v * (A.S g)⁻¹) * (A.lift (change g v))⁻¹

omit [IsTopologicalGroup U] [T2Space U] in
theorem expand (g : Spinor) (v : Four) :
    A.S g * A.lift v * (A.S g)⁻¹ = defect A g v * A.lift (change g v) := by
  rw [defect, inv_mul_cancel_right]

omit [IsTopologicalGroup U] [T2Space U] in
theorem central (g : Spinor) (v : Four) (u : U) :
    u * defect A g v = defect A g v * u := by
  apply D.central
  simp only [defect, map_mul, map_inv, A.project, A.cov, mul_inv_cancel]

theorem defect_add (g : Spinor) (v w : Four) :
    defect A g (v+w) = defect A g v * defect A g w := by
  apply mul_right_cancel (b := A.lift (change g (v+w)))
  rw [← expand, A.add_lift, map_add, A.add_lift]
  calc
    _ = (A.S g * A.lift v * (A.S g)⁻¹) * (A.S g * A.lift w * (A.S g)⁻¹) := by group
    _ = _ := by
      rw [expand, expand, ← mul_assoc, mul_assoc (defect A g v) (A.lift _), central]
      group

omit [IsTopologicalGroup U] [T2Space U] in
theorem defect_mul (g h : Spinor) (v : Four) :
    defect A (g*h) v = defect A h v * defect A g (change h v) := by
  apply mul_right_cancel (b := A.lift (change (g*h) v))
  rw [← expand, map_mul, change_mul, mul_assoc (defect _ _ _), ← expand]
  calc
    _ = A.S g * (A.S h * A.lift v * (A.S h)⁻¹) * (A.S g)⁻¹ := by group
    _ = _ := by rw [expand A h, ← mul_assoc, central]; group

omit [IsTopologicalGroup U] [T2Space U] in
theorem trivial {g : Spinor} (hg : Good A g) (v : Four) : defect A g v = 1 := by
  rw [defect, hg, mul_inv_cancel]

omit [IsTopologicalGroup U] [T2Space U] in
theorem conjugate {a : Spinor} (ha : Good A a) (g : Spinor) (v : Four) :
    defect A (a * g * a⁻¹) (change a v) = defect A g v := by
  have he := defect_mul A (a*g*a⁻¹) a v
  rw [inv_mul_cancel_right, defect_mul, trivial A ha, trivial A ha, mul_one, one_mul] at he
  exact he.symm

omit [IsTopologicalGroup U] [T2Space U] in
theorem defect_zero (v : Four) : defect A (X 0) v = 1 := by
  simp [X_zero, defect, change_one]

/-- Once the defect is additive in z, invariance under z ↦ −z
forces triviality by halving. -/
theorem even_zero (v : Four) (fixed : change rot v = v)
    (add : ∀ z u, defect A (X (z+u)) v = defect A (X u) v * defect A (X z) v)
    (z : ℂ) : defect A (X z) v = 1 := by
  have he := conjugate A (diagonal A Complex.I_ne_zero) (X (z/2)) v
  unfold rot at fixed
  rw [H_X Complex.I_ne_zero, Complex.I_sq, neg_one_mul, fixed] at he
  have h := add (z/2) (-(z/2))
  rw [add_neg_cancel, defect_zero, he, ← add, add_halves] at h
  exact h.symm

theorem top (z : ℂ) (r : ℝ) : defect A (X z) (up r) = 1 := by
  apply even_zero A _ _ _ z
  · rw [rot_action]; simp [up]
  · intro a b
    rw [X_add, defect_mul, shear_up]

theorem middle (z w : ℂ) : defect A (X z) (plane w) = 1 := by
  have add (u v) : defect A (X (u+v)) (plane w) =
      defect A (X v) (plane w) * defect A (X u) (plane w) := by
    rw [X_add, defect_mul, shear_plane, defect_add, top, mul_one]
  have he (a : ℂ) (ha : a ≠ 0) (hfix : change (H a) (plane w) = plane w) :
      defect A (X (a^2*z)) (plane w) = defect A (X z) (plane w) := by
    have h := conjugate A (diagonal A ha) (X z) (plane w)
    rw [H_X ha,hfix] at h
    exact h
  have h2 := he 2 two_ne_zero (stretch_action w)
  have h3 := he 3 (by norm_num) (by
    ext i
    fin_cases i <;> norm_num [change, H_mat (show (3:ℂ) ≠ 0 by norm_num), pack, unpack,
      plane, Matrix.vecMul, dotProduct, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> ring)
  let d := defect A (X z) (plane w)
  have hp (n : ℕ) : defect A (X (n*z)) (plane w) = d^n := by
    induction n with
    | zero => simp [defect_zero]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, add, ih, pow_succ']
  have h4 : d^4 = d := by rw [← hp]; norm_num at h2 ⊢; exact h2
  have h9 : d^9 = d := by rw [← hp]; norm_num at h3 ⊢; exact h3
  have hc : d^3 = 1 := by
    apply mul_right_cancel (b := d)
    rw [one_mul, ← pow_succ]
    exact h4
  rw [show (9:ℕ) = 3*3 by decide, pow_mul, hc, one_pow] at h9
  exact h9.symm

theorem bottom (z : ℂ) (r : ℝ) : defect A (X z) (down r) = 1 := by
  apply even_zero A _ _ _ z
  · rw [rot_action]; simp [down]
  · intro a b
    rw [X_add, defect_mul, shear_down, defect_add, defect_add, top, middle, mul_one, mul_one]

theorem upper (z : ℂ) : Good A (X z) := by
  intro v
  apply mul_inv_eq_one.mp
  change defect A (X z) v = 1
  rw [decompose v, defect_add, defect_add, top, middle, bottom, one_mul, one_mul]

theorem lower (z : ℂ) : Good A (Y z) := by
  have he := W_X one_ne_zero (-z)
  rw [inv_one, one_pow, one_mul, neg_neg] at he
  rw [← he]
  exact compose A (compose A (swap_good A) (upper A _)) (inverse A (swap_good A))

theorem covariance (g : Spinor) : Good A g := by
  have hw (z : ℂ) : Good A (W z) := compose A (compose A (upper A z) (lower A _)) (upper A z)
  by_cases h : mat g 1 0 = 0
  · rw [(small g h).2]
    exact compose A (upper A _) (compose A (hw _) (hw _))
  · rw [big g h]
    exact compose A (compose A (upper A _) (hw _)) (upper A _)

end
end FromAxioms.TranslationCovariance
