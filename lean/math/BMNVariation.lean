import math.BMNAction

/-!
# Boundary terms and the frequency test on the closed string
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Filter

/-- A mode condition on the two separate partial derivatives. No relation
between the two eigenvalues is imposed here. -/
structure Mode (X : Sheet) (w k : ℝ) : Prop where
  time : ∀ r σ, HasDerivAt (fun z => X.t (z,σ)) (-(w^2)*X.x (r,σ)) r
  space : ∀ r σ, HasDerivAt (fun z => X.s (r,z)) (-(k^2)*X.x (r,σ)) σ
  seam : ∀ r, X.s (r,π) = X.s (r,-π)

variable {X V : Sheet} {w k : ℝ}

theorem Mode.integrate_time (h : Mode X w k) (v : Fixed V) :
    (∫ p, X.t p*V.t p ∂measure) = w^2 * ∫ p, X.x p*V.x p ∂measure := by
  rw [time_first (show Continuous (fun p => X.t p*V.t p) from X.ct.mul V.ct),time_first (show Continuous (fun p => X.x p*V.x p) from X.cx.mul V.cx),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  have l := parts (u := fun z => X.t (z,σ)) (du := fun z => -(w^2)*X.x (z,σ))
    (v := fun z => V.x (z,σ)) (dv := fun z => V.t (z,σ))
    (by norm_num : (-1:ℝ) ≤ 1) (fun r => h.time r σ) (fun r => V.time r σ)
    (continuous_const.mul (X.cx.comp (continuous_id.prodMk continuous_const)))
    (V.ct.comp (continuous_id.prodMk continuous_const)) (by simp [(v σ).1,(v σ).2])
  simp_rw [mul_assoc,integral_const_mul,neg_mul,neg_neg] at l
  exact l

theorem Mode.integrate_space (h : Mode X w k) (V : Sheet) :
    (∫ p, X.s p*V.s p ∂measure) = k^2 * ∫ p, X.x p*V.x p ∂measure := by
  rw [space_first (show Continuous (fun p => X.s p*V.s p) from X.cs.mul V.cs),space_first (show Continuous (fun p => X.x p*V.x p) from X.cx.mul V.cx),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  have l := parts (u := fun z => X.s (r,z)) (du := fun z => -(k^2)*X.x (r,z))
    (v := fun z => V.x (r,z)) (dv := fun z => V.s (r,z))
    (neg_le_self pi_pos.le) (h.space r) (V.space r)
    (continuous_const.mul (X.cx.comp (continuous_const.prodMk continuous_id)))
    (V.cs.comp (continuous_const.prodMk continuous_id)) (by rw [h.seam,V.closed])
  simp_rw [mul_assoc,integral_const_mul,neg_mul,neg_neg] at l
  exact l

theorem Mode.variation (h : Mode X w k) (v : Fixed V) (g : ℝ) :
    HasDerivAt (fun a => action g (vary X V a))
      ((w^2 - (1 + g*k^2)) * ∫ p, X.x p*V.x p ∂measure) 0 := by
  have a := finite (show Continuous (fun p => X.t p*V.t p) from X.ct.mul V.ct)
  have b := (finite (show Continuous (fun p => X.s p*V.s p) from X.cs.mul V.cs)).const_mul g
  have c := finite (show Continuous (fun p => X.x p*V.x p) from X.cx.mul V.cx)
  have m : (∫ p, pairing g X V p ∂measure) =
      (w^2 - (1 + g*k^2)) * ∫ p, X.x p*V.x p ∂measure := by
    unfold pairing
    rw [integral_sub (f := fun p => X.t p*V.t p - g*(X.s p*V.s p)) (a.sub b) c,
      integral_sub a b,integral_const_mul,h.integrate_time v,h.integrate_space]
    ring
  rw [← m]
  exact first_variation g X V


def cutoff (r : ℝ) := (1-r^2)^2
def rate (r : ℝ) := 2*(1-r^2)*(-(2*r))

theorem cutoff_deriv (r : ℝ) : HasDerivAt cutoff (rate r) r := by
  simpa [cutoff,rate] using! ((((hasDerivAt_id' r).pow 2).const_sub 1).pow 2)

def test (X : Sheet) : Sheet where
  x p := cutoff p.1 * X.x p
  t p := rate p.1 * X.x p + cutoff p.1 * X.t p
  s p := cutoff p.1 * X.s p
  cx := Continuous.fun_mul (by unfold cutoff; fun_prop) X.cx
  ct := Continuous.fun_add (Continuous.fun_mul (by unfold rate; fun_prop) X.cx)
    (Continuous.fun_mul (by unfold cutoff; fun_prop) X.ct)
  cs := Continuous.fun_mul (by unfold cutoff; fun_prop) X.cs
  time r σ := (cutoff_deriv r).mul (X.time r σ)
  space r σ := (X.space r σ).const_mul (cutoff r)
  closed r := by rw [X.closed]

theorem test_fixed (X : Sheet) : Fixed (test X) := by
  intro σ
  norm_num [test,cutoff]

theorem Mode.stationary_iff (h : Mode X w k) (h0 : X.x (0,0) ≠ 0) (g : ℝ) :
    Stationary g X ↔ w^2 = 1 + g*k^2 := by
  constructor
  · intro H
    have q : 0 < ∫ p, X.x p*(test X).x p ∂measure := by
      apply positive (f := fun p => X.x p*(test X).x p) (X.cx.mul (test X).cx)
      · intro p
        change 0 ≤ X.x p * (cutoff p.1 * X.x p)
        rw [← mul_assoc,mul_comm (X.x p),mul_assoc,← sq]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · simpa [test,cutoff,sq] using mul_self_pos.mpr h0
    have eq := (h.variation (test_fixed X) g).unique (H (test X) (test_fixed X))
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right q.ne')
  · intro d V hV
    simpa [d] using h.variation hV g

end
end Theory.PlaneWave
