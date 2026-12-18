import math.AdSNullSection

/-!
# The metric induced by the Poincaré embedding and its conformal extension
-/
namespace Theory.PoincareAdS
noncomputable section
open Set Real Filter
open scoped Topology

variable {n : ℕ}

def dEta (q v : Boundary n) := -(2*q.1*v.1) + ∑ i, 2*q.2 i*v.2 i

theorem eta_pair (a b : ℝ) (q v : Boundary n) :
    eta (a • q + b • v) = a^2*eta q + a*b*dEta q v + b^2*eta v := by
  have e : squares (a • q.2 + b • v.2) = a^2*squares q.2 +
      (a*b)*(∑ i, 2*q.2 i*v.2 i) + b^2*squares v.2 := by
    simp only [squares, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [eta, dEta, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e]
  ring

theorem eta_diff {t : ℝ → ℝ} {y : ℝ → Along n} {u h : ℝ} {v : Along n}
    (ht : HasDerivAt t h u) (hy : HasDerivAt y v u) :
    HasDerivAt (fun s => eta (t s,y s)) (dEta (t u,y u) (h,v)) u := by
  have d : HasDerivAt (fun s => squares (y s)) (∑ i, 2*y u i*v i) u := by
    unfold squares
    apply HasDerivAt.fun_sum
    intro i _
    simpa [Pi.pow_def] using (hasDerivAt_pi.mp hy i).pow 2
  simpa [Pi.pow_def, Pi.neg_def, Pi.add_def, dEta, eta] using ((ht.pow 2).neg.add d)

def tangent (L z w : ℝ) (q v : Boundary n) : Ambient n :=
  let d := (2*z*w + dEta q v)/L
  (⟨d/2,v.1⟩, -d/2,v.2)

theorem section_diff (L : ℝ) {z t : ℝ → ℝ} {y : ℝ → Along n} {u w h : ℝ} {v : Along n}
    (hz : HasDerivAt z w u) (ht : HasDerivAt t h u) (hy : HasDerivAt y v u) :
    HasDerivAt (fun s => sectionPoint L (z s) (t s,y s)) (tangent L (z u) w (t u,y u) (h,v)) u := by
  have d := (((hz.pow 2).add (eta_diff ht hy)).div_const L)
  have e := ((((d.const_add L).div_const 2).ofReal_comp.add
    (ht.ofReal_comp.mul_const Complex.I)).prodMk (((d.const_sub L).div_const 2).prodMk hy))
  simpa [sectionPoint, tangent, Pi.pow_apply, Complex.mk_eq_add_mul_I, Pi.add_def] using e

theorem tangent_light (L z w : ℝ) (q v : Boundary n) :
    plus (tangent L z w q v) = 0 ∧
    minus (tangent L z w q v) = (2*z*w + dEta q v)/L ∧
    parallel (tangent L z w q v) = v := by
  simp [tangent,plus,minus,parallel]
  constructor <;> ring

theorem boundary_metric (L : ℝ) (q v : Boundary n) :
    quad (tangent L 0 0 q v) = eta v := by
  obtain ⟨a,_,b⟩ := tangent_light L 0 0 q v
  rw [quad_light,a,b,neg_zero,zero_mul,zero_add]

theorem quad_combination {L : ℝ} (hL : 0 < L) (z w a b : ℝ) (q v : Boundary n) :
    quad (a • sectionPoint L z q + b • tangent L z w q v) =
      -(a*z)^2 - 2*a*b*z*w + b^2 * eta v := by
  have ap (x y : Ambient n) : plus (x+y) = plus x + plus y := by simp [plus]; ring
  have am (x y : Ambient n) : minus (x+y) = minus x + minus y := by simp [minus]; ring
  have aq (x y : Ambient n) : parallel (x+y) = parallel x + parallel y := rfl
  have sm (r : ℝ) (x : Ambient n) : minus (r • x) = r*minus x := by simp [minus,mul_sub]
  obtain ⟨d,e,f⟩ := tangent_light L z w q v
  rw [quad_light,ap,am,aq,plus_smul,plus_smul,sm,sm,parallel_smul,parallel_smul,
    plus_section,minus_section,parallel_section,d,e,f,eta_pair]
  field_simp
  ring

def velocity (L z w : ℝ) (q v : Boundary n) : Ambient n :=
  (L/z) • tangent L z w q v + (-(L*w)/z^2) • sectionPoint L z q

theorem embed_diff (L : ℝ) {z t : ℝ → ℝ} {y : ℝ → Along n} {u w h : ℝ} {v : Along n}
    (hp : 0 < z u) (hz : HasDerivAt z w u) (ht : HasDerivAt t h u) (hy : HasDerivAt y v u) :
    HasDerivAt (fun s => embed L (z s) (t s,y s)) (velocity L (z u) w (t u,y u) (h,v)) u := by
  have dg := ((hasDerivAt_const u L).div hz hp.ne').smul (section_diff L hz ht hy)
  simpa [embed,velocity,Pi.smul_def,Pi.div_def] using! dg

/-- The interior metric has conformal factor L²/z². -/
theorem induced {L z : ℝ} (hL : 0 < L) (hz : 0 < z) (w : ℝ) (q v : Boundary n) :
    quad (velocity L z w q v) = L^2/z^2 * (w^2 + eta v) := by
  rw [velocity,add_comm,quad_combination hL]
  field_simp
  ring

/-- In logarithmic depth r = -log z this is the smooth metric used
in the curvature and field equations. -/
theorem logarithmic {L : ℝ} (hL : 0 < L) (r u : ℝ) (q v : Boundary n) :
    quad (velocity L (exp (-r)) (-(exp (-r)*u)) q v) =
      L^2*(u^2 + exp (2*r)*eta v) := by
  rw [induced hL (exp_pos _), exp_neg, two_mul, exp_add]
  have := exp_pos r
  field_simp

end
end Theory.PoincareAdS
