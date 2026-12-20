import math.ConnectionLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Lin–Lunin–Maldacena metric prescription

We use the orientation with positive angular one-form on the disk.
For a plane density f let u be its height extension, z = 1/2 − u
and exp G = √((1−u)/u). The two final arguments of the quadratic
form are squared speeds on the unit three-spheres. Definitions are
used at positive height and with 0 < u < 1.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Filter Topology Real
open scoped ComplexConjugate

def G (u : ℝ) := log (√((1-u)/u))
def lapse (y u : ℝ) := 2*y*cosh (G u)

def lineElement (y u α dt baseSq leftSq rightSq : ℝ) :=
  -(lapse y u)*(dt+α)^2 + baseSq / lapse y u +
    y * exp (G u) * leftSq + y * exp (-G u) * rightSq

def ansatz (f : ℂ → ℝ) (x : ℂ) (y dt : ℝ) (v : ℂ) (dy leftSq rightSq : ℝ) :=
  lineElement y (extend f x y) (conj (vector f x y) * v).im dt (‖v‖^2 + dy^2) leftSq rightSq

theorem warp_relation {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    (1/2 : ℝ) * tanh (G u) = 1/2 - u := by
  have h0 := hu.1
  have h1 := sub_pos.mpr hu.2
  have h : 0 < √((1-u)/u) := by positivity
  rw [tanh_eq, G, Real.exp_neg, Real.exp_log h]
  have e := Real.sq_sqrt (show 0 ≤ (1-u)/u by positivity)
  have e' := (eq_div_iff h0.ne').mp e
  field_simp
  nlinarith

theorem continuous_G {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) : ContinuousAt G u := by
  have h0 := hu.1
  have h1 := sub_pos.mpr hu.2
  unfold G
  fun_prop (disch := intros; positivity)

variable {x : ℂ} {y A B : ℝ}

theorem Chart.interior (p : Chart x y A B) : extend black x y ∈ Set.Ioo (0:ℝ) 1 := by
  have a := p.posA
  have b := p.posB
  rw [p.potential]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem Chart.warp (p : Chart x y A B) (hy : 0 < y) :
    y * exp (G (extend black x y)) = B := by
  have hA := p.posA
  have hB := p.posB
  rw [p.potential, G, show (1-A/(A+B))/(A/(A+B)) = B/A by field_simp; ring,
    Real.exp_log (by positivity)]
  apply (sq_eq_sq₀ (by positivity) hB.le).mp
  rw [mul_pow, p.height, Real.sq_sqrt (by positivity)]
  field_simp

theorem Chart.other_warp (p : Chart x y A B) (hy : 0 < y) :
    y * exp (-G (extend black x y)) = A := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne']
  apply mul_left_cancel₀ hy.ne'
  rw [← sq, p.height, mul_left_comm y, p.warp hy]

theorem Chart.lapse_eq (p : Chart x y A B) (hy : 0 < y) :
    lapse y (extend black x y) = A+B := by
  rw [lapse, cosh_eq]
  linear_combination p.warp hy + p.other_warp hy

theorem Chart.line (p : Chart x y A B) (hy : 0 < y) (dt : ℝ) (v : ℂ) (dy l r : ℝ) :
    ansatz black x y dt v dy l r =
      -(A+B)*(dt + oneForm x y v)^2 + (‖v‖^2+dy^2)/(A+B) + B*l + A*r := by
  rw [ansatz, black_vector x hy, lineElement, p.lapse_eq hy, p.warp hy, p.other_warp hy]
  rfl

theorem line_limit {u a : ℕ → ℝ} {U c : ℝ} (hy : 0 < y)
    (hu : Tendsto u atTop (𝓝 U)) (hi : U ∈ Set.Ioo (0:ℝ) 1)
    (ha : Tendsto a atTop (𝓝 c)) (dt b l r : ℝ) :
    Tendsto (fun n => lineElement y (u n) (a n) dt b l r) atTop
      (𝓝 (lineElement y U c dt b l r)) := by
  have t : Tendsto (fun n => G (u n)) atTop (𝓝 (G U)) :=
    (continuous_G hi).tendsto.comp hu
  have h0 : 2*y*cosh (G U) ≠ 0 := (mul_pos (by positivity) (Real.cosh_pos _)).ne'
  have k : Tendsto (fun n => lapse y (u n)) atTop (𝓝 (lapse y U)) :=
    (Real.continuous_cosh.continuousAt.tendsto.comp t).const_mul (2*y)
  have hp : Tendsto (fun n => exp (G (u n))) atTop (𝓝 (exp (G U))) :=
    Real.continuous_exp.continuousAt.tendsto.comp t
  have hm : Tendsto (fun n => exp (-G (u n))) atTop (𝓝 (exp (-G U))) :=
    Real.continuous_exp.continuousAt.tendsto.comp t.neg
  exact (((k.neg.mul ((ha.const_add dt).pow 2)).add
    ((tendsto_const_nhds (x := b)).div k h0)).add
      ((hp.const_mul y).mul_const l)).add ((hm.const_mul y).mul_const r)

theorem ansatz_limit (x : ℂ) (hy : 0 < y) (dt : ℝ) (v : ℂ) (dy l r : ℝ) :
    Tendsto (fun n => ansatz (scaled n) x y dt v dy l r) atTop
      (𝓝 (ansatz black x y dt v dy l r)) := by
  have h : (x,y) ∈ above y := show y ≤ y from le_rfl
  have u := (vacuum_limit hy).tendsto_at h
  have a := (vector_limit hy).tendsto_at h
  let F (z : ℂ) := (conj z * v).im
  have k : Continuous F := by unfold F; fun_prop
  have i := (k.tendsto (vector black x y)).comp a
  exact line_limit hy u (chart x hy).interior i dt (‖v‖^2+dy^2) l r

end
end Theory.Droplet
