import math.GalerkinPairLimit

/-!
# Completing an analytic family of test generators

A common bound on all mixed products and joint convergence on tests
give a reversible unitary propagator. The limit generator takes values
in the Hilbert space. Its values need not belong to the test domain.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : J → ℝ → Module.End ℂ D} {B : ℝ → D → H}
  {l : Filter J} {s : ℝ} {ψ φ : ℝ → H}

structure CompleteLaw (B : ℝ → D → H) : Prop where
  dense : Dense (D : Set H)
  unique : UniqueBounded B
  exists_solution : ∀ s x, ∃ ψ : ℝ → H, ψ s = x ∧ Equation B ψ ∧ ∀ t, ‖ψ t‖ ≤ ‖x‖

theorem Joint.complete [CompleteSpace H] [l.NeBot] (j : Joint l A B)
    (u : Mixed A) (p : ∀ i, System (A i)) : CompleteLaw B := by
  obtain ⟨y,_⟩ := (Eventually.of_forall (f := l) fun _ => trivial).exists
  have d := (p y).dense
  refine ⟨d,mixed_unique j u,fun s x => ?_⟩
  let U := Ultrafilter.of l
  let v i := (p i).motion s x
  have b (i t) : ‖v i t‖ ≤ ‖x‖ := (p i).short _ _ _
  choose ψ m a using fun t => weak_limit U (norm_nonneg x) (fun i => b i t)
  have k : Joint U A B := fun t z => (j t z).mono_left (prod_mono_left _ (Ultrafilter.of_le _))
  refine ⟨ψ,?_,k.pass (norm_nonneg x) b (fun i => (p i).weak s x) d a,m⟩
  apply ext_inner_right ℂ
  intro z
  exact tendsto_nhds_unique (a s z) (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
    congrArg (fun w => ⟪w,z⟫_ℂ) ((p i).initial s x).symm))

theorem Equation.add (h : Equation B ψ) (g : Equation B φ) : Equation B (ψ+φ) := by
  intro y t
  simpa only [Pi.add_def,inner_add_left] using (h y t).add (g y t)

theorem Equation.smul (h : Equation B ψ) (c : ℂ) : Equation B (c • ψ) := by
  intro y t
  simpa only [Pi.smul_def,inner_smul_left] using (h y t).const_mul (conj c)

namespace CompleteLaw
variable (p : CompleteLaw B)

def motion (s : ℝ) (x : H) := (p.exists_solution s x).choose

theorem initial (s : ℝ) (x : H) : p.motion s x s = x :=
  (p.exists_solution s x).choose_spec.1

theorem solves (s : ℝ) (x : H) : Equation B (p.motion s x) :=
  (p.exists_solution s x).choose_spec.2.1

theorem short (s : ℝ) (x : H) (t : ℝ) : ‖p.motion s x t‖ ≤ ‖x‖ :=
  (p.exists_solution s x).choose_spec.2.2 t

theorem bounded (s : ℝ) (x : H) : Bounded (p.motion s x) :=
  ⟨‖x‖,norm_nonneg _,p.short s x⟩

theorem identify (s : ℝ) (h : Equation B ψ) (b : Bounded ψ) {x : H} (e : ψ s = x) :
    ψ = p.motion s x := p.unique s _ _ h (p.solves _ _) b (p.bounded _ _) (e.trans (p.initial _ _).symm)

theorem compose (s u : ℝ) (x : H) : p.motion u (p.motion s x u) = p.motion s x :=
  (p.identify u (p.solves s x) (p.bounded _ _) rfl).symm

theorem norm (s : ℝ) (x : H) (t : ℝ) : ‖p.motion s x t‖ = ‖x‖ := by
  refine le_antisymm (p.short s x t) ?_
  have a := p.short t (p.motion s x t) s
  rwa [p.compose,p.initial] at a

def evolve (s t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun x := p.motion s x t
  invFun y := p.motion t y s
  left_inv x := by dsimp only; rw [p.compose,p.initial]
  right_inv x := by dsimp only; rw [p.compose,p.initial]
  map_add' x y := by
    have e := p.identify s ((p.solves s x).add (p.solves s y))
      ((p.bounded _ _).add (p.bounded _ _)) (x := x+y) (by rw [Pi.add_apply,p.initial,p.initial])
    exact congrFun e.symm t
  map_smul' c x := by
    have e := p.identify s ((p.solves s x).smul c) ((p.bounded _ _).smul c)
      (x := c • x) (by rw [Pi.smul_apply,p.initial])
    exact congrFun e.symm t
  norm_map' x := p.norm s x t

theorem composable (s u t : ℝ) (x : H) :
    p.evolve u t (p.evolve s u x) = p.evolve s t x :=
  congrFun (p.compose s u x) t

end CompleteLaw
end
end Theory.Galerkin
