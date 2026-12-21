import math.GalerkinTrace
import math.AnalyticOrbit

/-!
# Uniform analytic bounds imply uniqueness of bounded weak dynamics

Iterate the scalar equations on a string of test vectors. At each step
a real comparison function contributes one more factorial in the
denominator. A common positive convergence radius gives local equality
for every test, then connectedness gives equality for all times.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Set Filter Topology AnalyticOrbit
open scoped InnerProductSpace

variable {a M : ℝ} {n : ℕ}

theorem integrate {g d : ℝ → ℂ} (h : ∀ s, HasDerivAt g (d s) s) (v : g a = 0)
    (b : ∀ s, ‖d s‖ ≤ coeff |s-a| n * M) (t : ℝ) :
    ‖g t‖ ≤ coeff |t-a| (n+1) * M := by
  obtain ⟨σ,e,f⟩ : ∃ σ : ℝ, |σ| = 1 ∧ a+σ*|t-a| = t := by
    rcases le_total a t with p|p
    · exact ⟨1,abs_one,by rw [abs_of_nonneg (sub_nonneg.mpr p)]; ring⟩
    exact ⟨-1,by simp,by rw [abs_of_nonpos (sub_nonpos.mpr p)]; ring⟩
  have r (s : ℝ) : HasDerivAt (fun u => g (a+σ*u)) (σ • d (a+σ*s)) s := by
    simpa only [Function.comp_def,mul_one,add_comm a] using
      (h (a+σ*s)).scomp s (((hasDerivAt_id' s).const_mul σ).const_add a)
  have q (s : ℝ) : HasDerivAt (fun u => coeff u (n+1)*M) (coeff s n*M) s :=
    (derivative n s).mul_const M
  have j := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u _ => (r u).continuousAt.continuousWithinAt)
    (fun u _ => (r u).hasDerivWithinAt) (by simp [coeff,v]) q
    (fun u hu => by
      rw [norm_smul,Real.norm_eq_abs,e,one_mul]
      simpa only [add_sub_cancel_left,abs_mul,e,one_mul,abs_of_nonneg hu.1] using b (a+σ*u))
    (right_mem_Icc.mpr (abs_nonneg (t-a)))
  rwa [f] at j

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D} {ψ φ : ℝ → H}

def chain (B : ℝ → Module.End ℂ D) : List ℝ → Module.End ℂ D
  | [] => 1
  | s :: p => chain B p * B s

def UniformTests (B : ℝ → Module.End ℂ D) :=
  ∃ r : ℝ, 0 < r ∧ ∃ S : Set D,
    (∀ x : H, (∀ y ∈ S, ⟪x,y.val⟫_ℂ = 0) → x = 0) ∧
    ∀ y ∈ S, ∃ f : ℕ → ℝ, (∀ p, ‖chain B p y‖ ≤ f p.length) ∧
      Tendsto (fun n => coeff r n * f n) atTop (𝓝 0)

def Bounded (ψ : ℝ → H) := ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖ψ t‖ ≤ M

theorem Weak.repeated (h : Weak B ψ) (v : ψ a = 0) (w : 0 ≤ M)
    (b : ∀ s, ‖ψ s‖ ≤ M) (n : ℕ) (y : D) (C : ℝ)
    (p : ∀ q : List ℝ, q.length = n → ‖chain B q y‖ ≤ C) (t : ℝ) :
    ‖⟪ψ t,y.val⟫_ℂ‖ ≤ coeff |t-a| n * (M*C) := by
  induction n generalizing y t with
  | zero =>
    have e : ‖y.val‖ ≤ C := p [] rfl
    simpa [coeff] using (norm_inner_le_norm (ψ t) y.val).trans
      (mul_le_mul (b t) e (norm_nonneg _) w)
  | succ n ih =>
    refine integrate (h y) (by rw [v,inner_zero_left]) (fun s => ih (B s y) ?_ s) t
    intro q e
    exact p (s :: q) (by simp [e])

theorem Weak.sub (h : Weak B ψ) (g : Weak B φ) : Weak B (ψ - φ) := by
  intro y s
  simpa only [Pi.sub_def,inner_sub_left] using (h y s).sub (g y s)

omit [InnerProductSpace ℂ H] in
theorem Bounded.sub (h : Bounded ψ) (g : Bounded φ) : Bounded (ψ - φ) := by
  obtain ⟨C,u,c⟩ := h
  obtain ⟨K,v,k⟩ := g
  exact ⟨C+K,by positivity,fun t => (norm_sub_le (ψ t) (φ t)).trans (add_le_add (c t) (k t))⟩

theorem Weak.trivial (h : Weak B ψ) (p : UniformTests B)
    (b : Bounded ψ) (v : ψ a = 0) : ψ = 0 := by
  obtain ⟨M,w,m⟩ := b
  obtain ⟨r,l,S,s,g⟩ := p
  have local_zero (x y : ℝ) (o : ψ x = 0) (e : dist y x < r) : ψ y = 0 := by
    apply s
    intro z hz
    obtain ⟨f,c,k⟩ := g z hz
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have u : Tendsto (fun n => coeff r n * (M*f n)) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_left_comm M] using k.const_mul M
    apply ge_of_tendsto u
    refine Eventually.of_forall fun n => ?_
    refine (h.repeated o w m n z (f n) (fun q j => j ▸ c q) y).trans ?_
    have a : 0 ≤ f n := by
      simpa using (norm_nonneg _).trans (c (List.replicate n 0))
    rw [Real.dist_eq] at e
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) e.le _) (by positivity)) (by positivity)
  let A := {x | ψ x = 0}
  have so : IsOpen A := Metric.isOpen_iff.mpr fun x hx =>
    ⟨r,l,fun y hy => local_zero x y hx hy⟩
  have sc : IsOpen Aᶜ := Metric.isOpen_iff.mpr fun x hx =>
    ⟨r,l,fun y hy f => hx (local_zero y x f (by rw [dist_comm]; exact hy))⟩
  have all := IsClopen.eq_univ (show IsClopen A from ⟨isOpen_compl_iff.mp sc,so⟩) ⟨a,v⟩
  funext t
  change t ∈ A
  rw [all]
  exact mem_univ _

theorem Weak.unique (h : Weak B ψ) (g : Weak B φ) (p : UniformTests B)
    (b : Bounded ψ) (c : Bounded φ) (e : ψ a = φ a) : ψ = φ :=
  sub_eq_zero.mp ((h.sub g).trivial p (b.sub c) (a := a) (sub_eq_zero.mpr e))

end
end Theory.Galerkin
