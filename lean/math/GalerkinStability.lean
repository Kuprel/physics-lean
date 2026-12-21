import math.GalerkinPerturbation

/-!
# Strong stability with respect to the generator

The limit needs uniqueness. Approximations need only be bounded weak
solutions starting from the same vector. Bounds on products of the
varying generators uniform in the parameter are unnecessary.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped InnerProductSpace

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D} {A : J → ℝ → Module.End ℂ D}
  {s : ℝ} {x : H} {l : Filter J} {v : J → ℝ → H}

structure Varying (A : J → ℝ → Module.End ℂ D) (s : ℝ) (x : H) (v : J → ℝ → H) : Prop where
  short : ∀ i t, ‖v i t‖ ≤ ‖x‖
  initial : ∀ i, v i s = x
  solves : ∀ i, Weak (A i) (v i)

variable (p : System B) (g : Approaches l A B) (h : Varying A s x v)

include g h in
theorem System.scalar_stable (t : ℝ) (y : H) :
    Tendsto (fun i => ⟪v i t,y⟫_ℂ) l (𝓝 ⟪p.motion s x t,y⟫_ℂ) := by
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro U k
  choose ψ b a using fun r => weak_limit U (norm_nonneg x) (fun i => h.short i r)
  have q : Approaches U A B := fun t z => (g t z).mono_left (prod_mono_left _ k)
  have d := changing_tests (norm_nonneg x) h.short h.solves q a
  have e : ψ s = x := by
    apply ext_inner_right ℂ
    intro z
    exact tendsto_nhds_unique (a s z) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => congrArg (fun w => ⟪w,z⟫_ℂ) (h.initial i).symm))
  rw [← p.identify s d ⟨_,norm_nonneg x,b⟩ e]
  exact a t y

include g h in
theorem System.stable (t : ℝ) :
    Tendsto (fun i => v i t) l (𝓝 (p.motion s x t)) := by
  let y := p.motion s x t
  have a := p.scalar_stable g h t y
  have d : Tendsto (fun i => ‖y‖^2 - 2*(⟪v i t,y⟫_ℂ).re + ‖y‖^2) l (𝓝 0) := by
    have u : ‖y‖^2 - 2*(⟪y,y⟫_ℂ).re + ‖y‖^2 = 0 := by
      simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using!
        (norm_sub_sq (𝕜 := ℂ) y y).symm
    rw [← u]
    exact (tendsto_const_nhds.sub ((Complex.continuous_re.continuousAt.tendsto.comp
      a).const_mul 2)).add_const _
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [d.eventually (gt_mem_nhds (pow_pos e 2))] with i hi
  apply (sq_lt_sq₀ dist_nonneg e.le).mp
  rw [dist_eq_norm_sub,norm_sub_sq (𝕜 := ℂ)]
  apply lt_of_le_of_lt _ hi
  exact add_le_add (sub_le_sub
    (pow_le_pow_left₀ (norm_nonneg _) ((h.short i _).trans_eq (p.norm s x t).symm) _) le_rfl) le_rfl

include g in
theorem System.continuous_dependence (q : ∀ i, System (A i)) (s t : ℝ) (x : H) :
    Tendsto (fun i => (q i).evolve s t x) l (𝓝 (p.evolve s t x)) :=
  p.stable g (v := fun i => (q i).motion s x)
    ⟨fun i => (q i).short _ _,fun i => (q i).initial _ _,fun i => (q i).weak _ _⟩ t

end
end Theory.Galerkin
