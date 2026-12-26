import Mathlib
import math.Irreducible

/-!
# Exponential decay from a quadratic loss under resampling

Let M be the average of two orthogonal projections in a positive
bilinear form, such as the covariance of two real observables. Suppose
the first n applications of M leave the cross pairing unchanged. This
is the finite propagation property needed here.

If the two squared projection losses sum to at least 2 a² times the
variance, the covariance is at most twice the product of standard
deviations times exp (−n a). In particular, a loss of order d⁻² gives
decay on a scale of d steps. The energy identity for the Chebyshev
recurrence avoids taking a quotient by the null space of the form.
-/

set_option autoImplicit false

namespace Theory.WilsonChebyshev
open Real Filter Topology Set
noncomputable section

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
/-- Positive, possibly degenerate, real bilinear form. In particular
the argument applies directly to covariance, where constants have zero norm. -/
structure Form (X : Type*) [AddCommGroup X] [Module ℝ X] where
  pair : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  symm : ∀ x y, pair x y = pair y x
  nonneg : ∀ x, 0 ≤ pair x x

namespace Form
variable (p : Form X)

/-- A version of Cauchy-Schwarz with no division by a seminorm. -/
theorem square (x y : X) : (p.pair x y)^2 ≤ p.pair x x * p.pair y y := by
  by_cases h : p.pair x x = 0
  · suffices e : p.pair x y = 0 by simp [e,h]
    let z := p.pair x y
    have a := p.nonneg (((p.pair y y + 1)/2) • x - z • y)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,p.symm y x,h,z] at a
    nlinarith [sq_nonneg (p.pair x y)]
  have l := lt_of_le_of_ne (p.nonneg x) (Ne.symm h)
  apply le_of_mul_le_mul_left _ l
  have a := p.nonneg (p.pair x y • x - p.pair x x • y)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,p.symm y x] at a
  linarith

def Symmetric (B : X →ₗ[ℝ] X) : Prop := ∀ x y, p.pair (B x) y = p.pair x (B y)

def Contraction (B : X →ₗ[ℝ] X) : Prop := ∀ x, p.pair (B x) (B x) ≤ p.pair x x

end Form

/-- The second kind recurrence, indexed so that u₀ = 0 and u₁ = x. -/
def aux (B : X →ₗ[ℝ] X) (x : X) : ℕ → X
  | 0 => 0
  | 1 => x
  | n+2 => (2:ℝ) • B (aux B x (n+1)) - aux B x n

/-- The first kind recurrence applied to x. -/
def wave (B : X →ₗ[ℝ] X) (x : X) (n : ℕ) := aux B x (n+1) - B (aux B x n)

theorem wave_zero (B : X →ₗ[ℝ] X) (x : X) : wave B x 0 = x := by
  simp [wave,aux]

theorem wave_step (B : X →ₗ[ℝ] X) (x : X) (n : ℕ) :
    wave B x (n+1) = B (aux B x (n+1)) - aux B x n := by
  unfold wave
  rw [aux,two_smul]
  abel

theorem wave_one (B : X →ₗ[ℝ] X) (x : X) : wave B x 1 = B x := by
  rw [wave_step]
  simp [aux]

theorem wave_rec (B : X →ₗ[ℝ] X) (x : X) (n : ℕ) :
    wave B x (n+2) = (2:ℝ) • B (wave B x (n+1)) - wave B x n := by
  rw [wave_step B x (n+1),wave_step B x n,aux]
  unfold wave
  rw [map_sub,map_smul,map_sub,two_smul,two_smul]
  abel

namespace Form
variable {p : Form X} {B : X →ₗ[ℝ] X}

/-- Conservation of the discrete wave energy. -/
theorem energy_step (s : p.Symmetric B) (x y : X) :
    p.pair (B y - x) (B y - x) + p.pair y y - p.pair (B y) (B y) =
      p.pair (y - B x) (y - B x) + p.pair x x - p.pair (B x) (B x) := by
  simp only [map_sub,LinearMap.sub_apply,s y x,s x y]
  ring

theorem energy (s : p.Symmetric B) (x : X) (n : ℕ) :
    p.pair (wave B x n) (wave B x n) + p.pair (aux B x n) (aux B x n) -
      p.pair (B (aux B x n)) (B (aux B x n)) = p.pair x x := by
  induction n with
  | zero => simp [wave_zero,aux]
  | succ n ih =>
    rw [wave_step,energy_step s]
    exact ih

theorem wave_le (s : p.Symmetric B) (c : p.Contraction B) (x : X) (n : ℕ) :
    p.pair (wave B x n) (wave B x n) ≤ p.pair x x := by
  linarith only [energy s x n,c (aux B x n)]

end Form

theorem cosh_rec (a : ℝ) (n : ℕ) :
    cosh ((n+2:ℕ)*a) = 2*cosh a * cosh ((n+1:ℕ)*a) - cosh (n*a) := by
  have u := cosh_add ((n+1:ℕ)*a) a
  have v := cosh_sub ((n+1:ℕ)*a) a
  rw [show (↑(n+1:ℕ):ℝ)*a+a = (↑(n+2:ℕ):ℝ)*a by push_cast; ring] at u
  rw [show (↑(n+1:ℕ):ℝ)*a-a = (n:ℝ)*a by push_cast; ring] at v
  linarith

namespace Form
variable {p : Form X} {M : X →ₗ[ℝ] X}

def Flat (p : Form X) (M : X →ₗ[ℝ] X) (x y : X) (k : ℕ) : Prop :=
  ∀ j ≤ k, p.pair (M^[j] x) y = p.pair x y

theorem Flat.restrict {x y : X} {m n : ℕ} (h : p.Flat M x y n) (b : m ≤ n) :
    p.Flat M x y m := fun j hj => h j (hj.trans b)

theorem Flat.advance {x y : X} {n : ℕ} (h : p.Flat M x y (n+1)) :
    p.Flat M (M x) y n := by
  intro j hj
  rw [← Function.iterate_succ_apply, h (j+1) (Nat.succ_le_succ hj)]
  exact (h 1 (by omega)).symm

theorem amplified (s : p.Symmetric M) (a : ℝ) (y : X) (n : ℕ)
    (x : X) (h : p.Flat M x y n) :
    p.pair x (wave (cosh a • M) y n) = cosh (n*a) * p.pair x y := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [wave_zero]
  | one =>
    have e : p.pair (M x) y = p.pair x y := h 1 le_rfl
    rw [wave_one,LinearMap.smul_apply,map_smul,smul_eq_mul,← s,e]
    simp
  | more n ih jh =>
    have e : p.pair (M x) y = p.pair x y := h 1 (by omega)
    rw [wave_rec,map_sub,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      ← s,jh _ h.advance,ih _ (h.restrict (by omega)),e,cosh_rec]
    ring

end Form

namespace Form
variable {p : Form X} {M : X →ₗ[ℝ] X} {x y : X} {n : ℕ} {a : ℝ}

/-- Locality preserves each of the first n moments of a disjoint pair.
A contraction after multiplication by cosh a gives decay with exponent a. -/
theorem correlation (s : p.Symmetric M) (c : p.Contraction (cosh a • M))
    (h : p.Flat M x y n) :
    (cosh (n*a) * p.pair x y)^2 ≤ p.pair x x * p.pair y y := by
  have b : p.Symmetric (cosh a • M) := by
    intro u v
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,s u v]
  rw [← amplified s a y n x h]
  exact (p.square _ _).trans (mul_le_mul_of_nonneg_left (wave_le b c _ _) (p.nonneg x))

theorem decay (s : p.Symmetric M) (c : p.Contraction (cosh a • M))
    (h : p.Flat M x y n) {A : ℝ} (ha : 0 ≤ A) (b : p.pair x x * p.pair y y ≤ A^2) :
    |p.pair x y| ≤ 2 * A * exp (-(n*a)) := by
  have e := (sq_le_sq₀ (abs_nonneg _) ha).mp
    ((sq_abs _).trans_le ((correlation s c h).trans b))
  rw [abs_mul,abs_of_pos (cosh_pos _),cosh_eq] at e
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith [mul_nonneg (exp_pos (-(n*a))).le (abs_nonneg (p.pair x y))]

end Form

theorem cosh_factor {a : ℝ} (ha : 0 ≤ a) : (cosh a)^2 * (1 - a^2) ≤ 1 := by
  let f := fun x : ℝ => x * cosh x - sinh x
  have d (x) : HasDerivAt f (x * sinh x) x := by
    rw [show x * sinh x = 1 * cosh x + x * sinh x - cosh x by ring]
    exact ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
  have c : Differentiable ℝ f := fun x => (d x).differentiableAt
  have m : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) c.continuous.continuousOn c.differentiableOn
    intro x hx
    have p : 0 ≤ x := interior_subset hx
    rw [(d x).deriv]
    exact mul_nonneg p (Real.sinh_nonneg_iff.mpr p)
  have e : sinh a ≤ a*cosh a := by
    have k := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha
    simpa [f,sub_nonneg] using k
  have z := pow_le_pow_left₀ (sinh_nonneg_iff.mpr ha) e 2
  rw [mul_pow] at z
  linarith only [z,cosh_sq_sub_sinh_sq a]

def average (P Q : X →ₗ[ℝ] X) : X →ₗ[ℝ] X := (1/2:ℝ) • (P + Q)

namespace Form
variable {p : Form X} {P Q : X →ₗ[ℝ] X}

def Orthogonal (p : Form X) (P : X →ₗ[ℝ] X) : Prop :=
  p.Symmetric P ∧ ∀ x, p.pair (P x) (P x) = p.pair x (P x)

def Poincare (p : Form X) (P Q : X →ₗ[ℝ] X) (a : ℝ) : Prop :=
  ∀ x, 2 * a^2 * p.pair x x ≤
    p.pair (x - P x) (x - P x) + p.pair (x - Q x) (x - Q x)

theorem symmetric_avg (b : p.Orthogonal P) (d : p.Orthogonal Q) :
    p.Symmetric (average P Q) := by
  intro u v
  simp only [average,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,smul_eq_mul,
    b.1 u v,d.1 u v]

theorem projection_cost (b : p.Orthogonal P) (x : X) :
    p.pair (x - P x) (x - P x) = p.pair x x - p.pair (P x) (P x) := by
  simp only [map_sub,LinearMap.sub_apply,b.2 x,b.1 x x]
  ring

end Form

namespace Form
variable {p : Form X} {P Q : X →ₗ[ℝ] X} {a : ℝ}

/-- It suffices to control a single auxiliary polynomial of one
observable. In particular a variance inequality need not hold
on time-independent mixtures of phases. -/
def loss (p : Form X) (P Q : X →ₗ[ℝ] X) (x : X) :=
  p.pair (x - P x) (x - P x) + p.pair (x - Q x) (x - Q x)

theorem one_contraction (b : p.Orthogonal P) (d : p.Orthogonal Q)
    (ha : 0 ≤ a) (x : X) (h : 2*a^2 * p.pair x x ≤ p.loss P Q x) :
    let B := cosh a • average P Q
    p.pair (B x) (B x) ≤ p.pair x x := by
  have f : p.pair (average P Q x) (average P Q x) ≤ (1 - a^2) * p.pair x x := by
    unfold loss at h
    rw [projection_cost b,projection_cost d] at h
    have t := p.nonneg (P x - Q x)
    simp only [map_sub,LinearMap.sub_apply] at t
    simp only [average,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,smul_eq_mul]
    linarith only [h,t]
  dsimp only
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left f (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (p.nonneg x) (cosh_factor ha)

theorem avg_contraction (b : p.Orthogonal P) (d : p.Orthogonal Q)
    (ha : 0 ≤ a) (h : p.Poincare P Q a) :
    p.Contraction (cosh a • average P Q) :=
  fun x => one_contraction b d ha x (h x)

theorem flat_swap {M : X →ₗ[ℝ] X} (s : p.Symmetric M) {x y : X} {n : ℕ}
    (h : p.Flat M x y n) : p.Flat M y x n := by
  have e (i : ℕ) (w : X) : p.pair (M^[i] w) y = p.pair w (M^[i] y) := by
    induction i generalizing w with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply,ih,s w,Function.iterate_succ_apply']
  intro i hi
  rw [p.symm _ x,← e i x,h i hi,p.symm]

theorem control (b : p.Orthogonal P) (d : p.Orthogonal Q) {a : ℝ} (ha : 0 ≤ a)
    (y : X) (n : ℕ)
    (j : let z := aux (cosh a • average P Q) y n
         2*a^2 * p.pair z z ≤ p.loss P Q z) :
    let w := wave (cosh a • average P Q) y n
    p.pair w w ≤ p.pair y y := by
  let B := cosh a • average P Q
  have r : p.Symmetric B := by
    intro u v
    simp only [B,LinearMap.smul_apply,map_smul,smul_eq_mul,symmetric_avg b d u v]
  have k := one_contraction b d ha (aux B y n) j
  change p.pair (B (aux B y n)) (B (aux B y n)) ≤ _ at k
  change p.pair (wave B y n) (wave B y n) ≤ _
  linarith only [energy r y n,k]

/-- A single polynomial test at the separation in question suffices. -/
theorem tested (b : p.Orthogonal P) (d : p.Orthogonal Q) (ha : 0 ≤ a)
    {x y : X} {n : ℕ} (h : p.Flat (average P Q) x y n)
    (j : let z := aux (cosh a • average P Q) x n
         2*a^2 * p.pair z z ≤ p.loss P Q z) :
    (cosh (n*a) * p.pair x y)^2 ≤ p.pair x x * p.pair y y := by
  let M := average P Q
  let B := cosh a • M
  have s : p.Symmetric M := symmetric_avg b d
  have e : p.pair (wave B x n) (wave B x n) ≤ p.pair x x := control b d ha x n j
  rw [p.symm x y,← amplified s a x n y (flat_swap s h),mul_comm (p.pair x x)]
  exact (p.square _ _).trans (mul_le_mul_of_nonneg_left e (p.nonneg y))

/-- An order a² lower bound on the sum of the two resampling losses
gives decay with exponent a per step, independent of the number of sites. -/
theorem accelerated (b : p.Orthogonal P) (d : p.Orthogonal Q)
    (ha : 0 ≤ a) (h : p.Poincare P Q a) {x y : X} {n : ℕ}
    (flat : p.Flat (average P Q) x y n) {A : ℝ} (hA : 0 ≤ A)
    (bd : p.pair x x * p.pair y y ≤ A^2) :
    |p.pair x y| ≤ 2 * A * exp (-(n*a)) :=
  decay (symmetric_avg b d) (avg_contraction b d ha h) flat hA bd

end Form

namespace Form
variable {p : Form X} {M P Q : X →ₗ[ℝ] X}

/-- A covariance with the conditional average of a variable equals
the variance of that average. The squared variance cancels one factor
in Cauchy–Schwarz. No norm of the original observable occurs. -/
theorem compression (s : p.Symmetric M) (a : ℝ) {x y : X} {n : ℕ}
    (f : p.Flat M x y n) (h : p.pair x y = p.pair x x) :
    let w := wave (cosh a • M) y n
    cosh (n*a)^2 * p.pair x x ≤ p.pair w w := by
  let w := wave (cosh a • M) y n
  change _ ≤ p.pair w w
  rcases (p.nonneg x).eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact p.nonneg w
  apply le_of_mul_le_mul_left _ e
  have b : (p.pair x w)^2 ≤ p.pair x x * p.pair w w := p.square x w
  rw [show p.pair x w = cosh (n*a)*p.pair x x by rw [← h]; exact amplified s a y n x f,
    mul_pow] at b
  linarith only [b]

end Form

end
end Theory.WilsonChebyshev
