import math.AdSGlobalTime
import math.LLMGlobal

/-!
# Independent quadric description of the limiting line element

Use the existing universal time cover of the unit AdS hyperboloid in
signature (2,4). The other factor is the unit sphere in Euclidean
six-space. Both use three-sphere angular variables in ℝ⁴.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Real PoincareAdS

abbrev Four := Space 3
abbrev Six := Ambient 3

def sphereSq (x : Six) := ‖x.1‖^2 + spaceSq x.2
def adsPoint (t ρ : ℝ) (p : Four) : Six := (polarPoint (cosh ρ) t, sinh ρ • p)
def spherePoint (ψ θ : ℝ) (q : Four) : Six := (polarPoint (cos θ) ψ, sin θ • q)

def dot (p u : Four) := p.1*u.1 + ∑ i, p.2 i * u.2 i

theorem four_scale (a : ℝ) (p : Four) : spaceSq (a • p) = a^2 * spaceSq p := by
  simp [spaceSq, squares, mul_pow, mul_add, Finset.mul_sum]

theorem four_pair (a b : ℝ) (p u : Four) :
    spaceSq (a • u + b • p) = a^2 * spaceSq u + b^2 * spaceSq p + 2*a*b*dot p u := by
  have h (i : Fin 3) : (a * u.2 i + b * p.2 i)^2 =
      a^2 * (u.2 i)^2 + b^2 * (p.2 i)^2 + 2*a*b*(p.2 i*u.2 i) := by ring
  simp only [spaceSq, squares, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem four_normal {p : ℝ → Four} {u : Four} {s : ℝ} (hp : HasDerivAt p u s)
    (h : ∀ t, spaceSq (p t) = 1) : dot (p s) u = 0 := by
  have a : HasDerivAt (fun t => (p t).1) u.1 s := by simpa using hp.hasFDerivAt.fst.hasDerivAt
  have b : HasDerivAt (fun t => (p t).2) u.2 s := by simpa using hp.hasFDerivAt.snd.hasDerivAt
  have e : HasDerivAt (fun t => squares (p t).2) (∑ i, 2*(p s).2 i * u.2 i) s := by
    unfold squares
    apply HasDerivAt.fun_sum
    intro i _
    simpa [Pi.pow_def] using (hasDerivAt_pi.mp b i).pow 2
  have d : HasDerivAt (fun t => spaceSq (p t)) (2*dot (p s) u) s := by
    apply ((a.pow 2).add e).congr_deriv
    simp [dot, mul_add, Finset.mul_sum, mul_assoc]
  simp_rw [h] at d
  linarith [d.unique (hasDerivAt_const s (1:ℝ))]

variable {p q : Four}

theorem ads_lift (t ρ : ℝ) (hp : spaceSq p = 1) :
    (projection 3 (show (0:ℝ) < 1 by norm_num) (t,sinh ρ • p)).val = adsPoint t ρ p := by
  have e : PoincareAdS.radius 1 (sinh ρ • p) = cosh ρ := by
    rw [PoincareAdS.radius, four_scale, hp, mul_one, one_pow, ← Real.cosh_sq',
      Real.sqrt_sq (cosh_pos ρ).le]
  change (PoincareAdS.radius 1 (sinh ρ • p) • (Circle.exp t : ℂ), sinh ρ • p) = _
  rw [e, Complex.real_smul, Circle.coe_exp]
  rfl

theorem on_ads (t ρ : ℝ) (hp : spaceSq p = 1) : adsPoint t ρ p ∈ hyperboloid 3 1 := by
  rw [← ads_lift _ _ hp]
  exact Subtype.property _

theorem on_sphere (ψ θ : ℝ) (hq : spaceSq q = 1) : sphereSq (spherePoint ψ θ q) = 1 := by
  change ‖polarPoint (cos θ) ψ‖^2 + spaceSq (sin θ • q) = 1
  rw [polar_sq, four_scale, hq, mul_one, cos_sq_add_sin_sq]

def adsVelocity (t ρ dt u : ℝ) (p a : Four) : Six :=
  (polarSpeed (cosh ρ) t (sinh ρ*u) dt, sinh ρ • a + (cosh ρ*u) • p)

def sphereVelocity (ψ θ w v : ℝ) (q b : Four) : Six :=
  (polarSpeed (cos θ) ψ (-sin θ*v) w, sin θ • b + (cos θ*v) • q)

theorem induced (t ρ ψ θ dt u v w : ℝ) (a b : Four)
    (hp : spaceSq p = 1) (hq : spaceSq q = 1) (ha : dot p a = 0) (hb : dot q b = 0) :
    quad (adsVelocity t ρ dt u p a) + sphereSq (sphereVelocity ψ θ w v q b) =
      global ρ θ dt u v w (spaceSq a) (spaceSq b) := by
  simp only [quad, sphereSq, adsVelocity, sphereVelocity, polar_speed, four_pair, hp, hq, ha, hb, global]
  linear_combination u^2 * cosh_sq_sub_sinh_sq ρ + v^2 * sin_sq_add_cos_sq θ

end
end Theory.Droplet
