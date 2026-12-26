import Mathlib
import math.Irreducible

/-!
# Cauchy data from the unit source

After spatial smearing write u for the response and v for the response
tested against the spatial Klein–Gordon operator. The weak Green identity
on the positive half-line determines both initial values. A cubic test
and its first two derivatives vanish at the far endpoint, so extending
it by zero is legitimate for a second order equation.
-/

namespace Theory.GreenImpulse
noncomputable section
open MeasureTheory Set Filter Topology

def moment (n : ℕ) (u : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, (t-s)^n * u s

theorem start (n : ℕ) (u : ℝ → ℝ) : moment n u 0 = 0 := by simp [moment]

variable {u v : ℝ → ℝ}

theorem first (hu : Continuous u) (t : ℝ) : HasDerivAt (moment 0 u) (u t) t := by
  rw [show moment 0 u = fun b => ∫ s in (0 : ℝ)..b, u s by funext b; simp [moment]]
  exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
    (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt

theorem primitive_cont (hu : Continuous u) : Continuous (moment 0 u) :=
  continuous_iff_continuousAt.mpr fun t => (first hu t).continuousAt

theorem recursion (hu : Continuous u) (n : ℕ) (t : ℝ) :
    moment (n+1) u t = (n+1 : ℝ) * moment n (moment 0 u) t := by
  let a (s : ℝ) := (t-s)^(n+1) * u s
  let b (s : ℝ) := (n+1 : ℝ) * ((t-s)^n * moment 0 u s)
  let F (s : ℝ) := (t-s)^(n+1) * moment 0 u s
  have hd (s : ℝ) : HasDerivAt F (a s - b s) s := by
    apply ((((hasDerivAt_id' s).const_sub t).fun_pow (n+1)).mul (first hu s)).congr_deriv
    simp only [a,b,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have hc := primitive_cont hu
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have h := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := t) F
    (f' := fun s => a s - b s) (funext fun s => (hd s).deriv)
    (fun s _ => (hd s).differentiableAt) (ca.sub cb).continuousOn
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)] at h
  simp only [F, sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, start, mul_zero,
    a, b, intervalIntegral.integral_const_mul (n+1 : ℝ)] at h
  exact sub_eq_zero.mp h

theorem slope (hu : Continuous u) (n : ℕ) (t : ℝ) :
    HasDerivAt (moment (n+1) u) ((n+1 : ℝ) * moment n u t) t := by
  induction n generalizing u with
  | zero =>
    rw [show moment 1 u = fun s => ((0 : ℕ)+1 : ℝ) * moment 0 (moment 0 u) s from
      funext (recursion hu 0)]
    exact (first (primitive_cont hu) t).const_mul _
  | succ n ih =>
    rw [show moment (n+1+1) u = fun s => ((↑(n+1 : ℕ) : ℝ)+1) *
      moment (n+1) (moment 0 u) s from funext (recursion hu (n+1)), recursion hu n t]
    exact (ih (primitive_cont hu)).const_mul _

theorem same_right {f g : ℝ → ℝ} {t a b : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, 0 ≤ s → f s = g s) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    a = b := by
  have hd := uniqueDiffOn_Ici (0 : ℝ) t ht
  exact (hf.hasDerivWithinAt.derivWithin hd).symm.trans
    ((hg.hasDerivWithinAt.congr (fun s hs => h s hs) (h t ht)).derivWithin hd)

/-- Weak equation against compactly truncated time tests on the half-line.
The mass term and the negative spatial Laplacian are both included in v. -/
def Source (u v : ℝ → ℝ) (q : ℝ) :=
  ∀ T : ℝ, 0 ≤ T → ∀ f g h : ℝ → ℝ,
    (∀ s, HasDerivAt f (g s) s) → (∀ s, HasDerivAt g (h s) s) → Continuous h →
    f T = 0 → g T = 0 → h T = 0 →
    (∫ s in (0 : ℝ)..T, h s * u s + f s * v s) = f 0 * q

variable {q : ℝ}

theorem cubic (hu : Continuous u) (hv : Continuous v) (hw : Source u v q)
    (t : ℝ) (ht : 0 ≤ t) :
    6 * moment 1 u t + moment 3 v t = t^3 * q := by
  have h := hw t ht (fun s => (t-s)^3) (fun s => -3 * (t-s)^2) (fun s => 6 * (t-s))
    (fun s => by
      apply (((hasDerivAt_id' s).const_sub t).fun_pow 3).congr_deriv
      norm_num)
    (fun s => by
      apply ((((hasDerivAt_id' s).const_sub t).fun_pow 2).const_mul (-3)).congr_deriv
      norm_num; ring) (by fun_prop) (by simp) (by simp) (by simp)
  have hc : Continuous (fun s => 6 * (t-s) * u s) := by fun_prop
  have hd : Continuous (fun s => (t-s)^3 * v s) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    sub_zero] at h
  simp only [moment, pow_one, ← intervalIntegral.integral_const_mul, ← mul_assoc]
  exact h

theorem integrated (hu : Continuous u) (hv : Continuous v) (hw : Source u v q)
    (t : ℝ) (ht : 0 ≤ t) :
    u t = t * q - moment 1 v t := by
  have h₁ (s : ℝ) (hs : 0 ≤ s) :
      6 * moment 0 u s + 3 * moment 2 v s = 3 * s^2 * q := by
    have e := same_right hs (cubic hu hv hw)
      (((slope hu 0 s).const_mul 6).add (slope hv 2 s)) (((hasDerivAt_id' s).fun_pow 3).mul_const q)
    norm_num at e
    exact e
  have h₂ := same_right ht h₁ (((first hu t).const_mul 6).add ((slope hv 1 t).const_mul 3))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul 3).mul_const q)
  norm_num at h₂
  linarith

theorem value (hu : Continuous u) (hv : Continuous v) (hw : Source u v q) : u 0 = 0 := by
  rw [integrated hu hv hw 0 le_rfl, start, zero_mul, sub_zero]

end
end Theory.GreenImpulse
