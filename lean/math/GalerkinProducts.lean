import math.GalerkinStability

/-!
# Uniqueness for limits of unbounded generators

A limit of test operators need not map the common test domain back
into itself. It suffices to control mixed products of approximating
operators. Each factor can have a different parameter and time.
The limiting equation is tested only on the original domain.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Set Filter Topology AnalyticOrbit
open scoped InnerProductSpace

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : J → ℝ → Module.End ℂ D} {B : ℝ → D → H}
  {l : Filter J} {a M : ℝ} {ψ φ : ℝ → H}

def Equation (B : ℝ → D → H) (ψ : ℝ → H) : Prop :=
  ∀ y : D, ∀ t, HasDerivAt (fun s => ⟪ψ s,y.val⟫_ℂ) ⟪ψ t,B t y⟫_ℂ t

def Joint (l : Filter J) (A : J → ℝ → Module.End ℂ D) (B : ℝ → D → H) : Prop :=
  ∀ t : ℝ, ∀ y : D, Tendsto (fun i : J × ℝ => (A i.1 i.2 y).val)
    (l ×ˢ 𝓝 t) (𝓝 (B t y))

def product (A : J → ℝ → Module.End ℂ D) : List (J × ℝ) → Module.End ℂ D
  | [] => 1
  | i :: q => product A q * A i.1 i.2

def Mixed (A : J → ℝ → Module.End ℂ D) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ S : Set D,
    (∀ x : H, (∀ y ∈ S, ⟪x,y.val⟫_ℂ = 0) → x = 0) ∧
    ∀ y ∈ S, ∃ f : ℕ → ℝ, (∀ p, ‖product A p y‖ ≤ f p.length) ∧
      Tendsto (fun n => coeff r n * f n) atTop (𝓝 0)

def UniqueBounded (B : ℝ → D → H) :=
  ∀ (a : ℝ) (ψ φ : ℝ → H), Equation B ψ → Equation B φ →
    Bounded ψ → Bounded φ → ψ a = φ a → ψ = φ

theorem Equation.sub (h : Equation B ψ) (g : Equation B φ) : Equation B (ψ - φ) := by
  intro y s
  simpa only [Pi.sub_def,inner_sub_left] using (h y s).sub (g y s)

theorem Joint.at_time (j : Joint l A B) (t : ℝ) (y : D) :
    Tendsto (fun i => (A i t y).val) l (𝓝 (B t y)) :=
  (j t y).comp (tendsto_id.prodMk tendsto_const_nhds)

variable [l.NeBot] (j : Joint l A B)
include j

theorem Equation.iterated (h : Equation B ψ) (v : ψ a = 0) (w : 0 ≤ M)
    (b : ∀ t, ‖ψ t‖ ≤ M) (n : ℕ) (y : D) (C : ℝ)
    (p : ∀ q : List (J × ℝ), q.length = n → ‖product A q y‖ ≤ C) (t : ℝ) :
    ‖⟪ψ t,y.val⟫_ℂ‖ ≤ coeff |t-a| n * (M*C) := by
  induction n generalizing y t with
  | zero =>
    have e : ‖y.val‖ ≤ C := p [] rfl
    simpa [coeff] using (norm_inner_le_norm (ψ t) y.val).trans
      (mul_le_mul (b t) e (norm_nonneg _) w)
  | succ n ih =>
    refine integrate (h y) (by rw [v,inner_zero_left]) (fun s => ?_) t
    apply le_of_tendsto (tendsto_const_nhds.inner (𝕜 := ℂ) (j.at_time s y)).norm
    refine Eventually.of_forall fun i => ih (A i s y) ?_ s
    intro q e
    exact p ((i,s) :: q) (by simp [e])

theorem Equation.vanish (h : Equation B ψ) (p : Mixed A)
    (b : Bounded ψ) (v : ψ a = 0) : ψ = 0 := by
  obtain ⟨M,w,m⟩ := b
  obtain ⟨r,o,S,s,g⟩ := p
  have local_zero (x y : ℝ) (e : ψ x = 0) (k : dist y x < r) : ψ y = 0 := by
    apply s
    intro z hz
    obtain ⟨f,c,t⟩ := g z hz
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have u : Tendsto (fun n => coeff r n * (M*f n)) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_left_comm M] using t.const_mul M
    apply ge_of_tendsto u
    refine Eventually.of_forall fun n => ?_
    refine (Equation.iterated j h e w m n z (f n) (fun q j₀ => j₀ ▸ c q) y).trans ?_
    have d : 0 ≤ f n := by
      obtain ⟨i,_⟩ := (Eventually.of_forall (f := l) fun _ => trivial).exists
      simpa using (norm_nonneg _).trans (c (List.replicate n (i,0)))
    rw [Real.dist_eq] at k
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) k.le _) (by positivity)) (by positivity)
  let F := {x | ψ x = 0}
  have so : IsOpen F := Metric.isOpen_iff.mpr fun x hx =>
    ⟨r,o,fun y hy => local_zero x y hx hy⟩
  have sc : IsOpen Fᶜ := Metric.isOpen_iff.mpr fun x hx =>
    ⟨r,o,fun y hy f => hx (local_zero y x f (by rw [dist_comm]; exact hy))⟩
  have all := IsClopen.eq_univ (show IsClopen F from ⟨isOpen_compl_iff.mp sc,so⟩) ⟨a,v⟩
  funext t
  change t ∈ F
  rw [all]
  exact mem_univ _

theorem mixed_unique (p : Mixed A) : UniqueBounded B := by
  intro a ψ φ h g b c e
  exact sub_eq_zero.mp (Equation.vanish j (h.sub g) p (b.sub c)
    (a := a) (sub_eq_zero.mpr e))

end
end Theory.Galerkin
