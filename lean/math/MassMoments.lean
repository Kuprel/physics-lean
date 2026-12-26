import Mathlib
import math.Irreducible

/-!
# Compact moment convergence from positivity

We will test z = exp(−tE). A positive linear reading on functions
of z ∈ [0,1] that converges on monomials converges on every continuous
function. There is no requirement that the readings have equal total mass.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open Set Filter Topology

abbrev Reading := (ℝ → ℝ) → ℝ

structure Positive (B : Reading) : Prop where
  add : ∀ {f g}, Continuous f → Continuous g → B (fun x => f x + g x) = B f + B g
  mul : ∀ (c : ℝ) {f}, Continuous f → B (fun x => c*f x) = c*B f
  mono : ∀ {f g}, Continuous f → Continuous g → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) → B f ≤ B g

variable {B : Reading}

theorem Positive.near (a : Positive B) {f g : ℝ → ℝ} (u : Continuous f) (v : Continuous g)
    {δ : ℝ} (e : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| < δ) :
    |B f - B g| ≤ δ * B (fun _ => 1) := by
  have t (l : ℝ) : B (fun _ => l) = l * B (fun _ => 1) := by
    simpa only [mul_one] using a.mul l (continuous_const (y := (1:ℝ)))
  have k : B g ≤ B (fun x => f x + δ) := by
    apply a.mono v (u.add continuous_const)
    intro x h
    simp only [Pi.add_apply]
    linarith only [(abs_lt.mp (e x h)).1]
  have j : B f ≤ B (fun x => g x + δ) := by
    apply a.mono u (v.add continuous_const)
    intro x h
    simp only [Pi.add_apply]
    linarith only [(abs_lt.mp (e x h)).2]
  rw [a.add u continuous_const,t] at k
  rw [a.add v continuous_const,t] at j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {I : Type*} {L : Filter I} {A : I → Reading}

theorem polynomials (a : ∀ᶠ i in L, Positive (A i)) (b : Positive B)
    (m : ∀ n : ℕ, Tendsto (fun i => A i (fun x => x^n)) L (𝓝 (B (fun x => x^n))))
    (q : Polynomial ℝ) :
    Tendsto (fun i => A i (fun x => q.eval x)) L (𝓝 (B (fun x => q.eval x))) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [b.add p.continuous q.continuous]
    apply (hp.add hq).congr'
    filter_upwards [a] with i h
    exact (h.add p.continuous q.continuous).symm
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    have d : Continuous (fun x : ℝ => x^n) := by fun_prop
    rw [b.mul c d]
    apply ((m n).const_mul c).congr'
    filter_upwards [a] with i h
    exact (h.mul c d).symm

theorem transfer (a : ∀ᶠ i in L, Positive (A i)) (b : Positive B)
    (m : ∀ n : ℕ, Tendsto (fun i => A i (fun x => x^n)) L (𝓝 (B (fun x => x^n))))
    {f : ℝ → ℝ} (c : Continuous f) :
    Tendsto (fun i => A i f) L (𝓝 (B f)) := by
  let one := fun _ : ℝ => (1:ℝ)
  have h : Tendsto (fun i => A i one) L (𝓝 (B one)) := by simpa [one] using m 0
  apply Metric.tendsto_nhds.mpr
  intro ε p
  let K := |B one|+1
  have u : B one < K := (le_abs_self _).trans_lt (lt_add_one _)
  have v : 0 < K := by unfold K; positivity
  let δ := ε/(4*K)
  have r : 0 < δ := by unfold δ; positivity
  have z : δ*K = ε/4 := by unfold δ; field_simp
  obtain ⟨q,e⟩ := exists_polynomial_near_of_continuousOn 0 1 f c.continuousOn δ r
  have g : |B (fun x => q.eval x) - B f| ≤ ε/4 :=
    (b.near q.continuous c e).trans ((mul_le_mul_of_nonneg_left u.le r.le).trans_eq z)
  have w := Metric.tendsto_nhds.mp (polynomials a b m q) (ε/2) (half_pos p)
  filter_upwards [a,h.eventually (gt_mem_nhds u),w] with i o k d
  have j : |A i (fun x => q.eval x) - A i f| ≤ ε/4 :=
    (o.near q.continuous c e).trans ((mul_le_mul_of_nonneg_left (le_of_lt k) r.le).trans_eq z)
  rw [Real.dist_eq] at d ⊢
  rw [abs_lt] at d ⊢
  rw [abs_le] at j g
  constructor <;> linarith

end
end Theory.MassUV
