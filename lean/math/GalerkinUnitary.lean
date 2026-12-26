import math.GalerkinExistence
import math.GalerkinUniqueness

/-!
# Reversibility of the limiting evolution

Uniqueness permits restarting at every time. Thus the contractions
are invertible with contractive inverses, so they are isometries.
The scalar test equations now give strong continuity.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D} {ψ φ : ℝ → H}

theorem Weak.add (h : Weak B ψ) (g : Weak B φ) : Weak B (ψ+φ) := by
  intro y s
  simpa only [Pi.add_def,inner_add_left] using (h y s).add (g y s)

theorem Weak.smul (h : Weak B ψ) (c : ℂ) : Weak B (c • ψ) := by
  intro y s
  simpa only [Pi.smul_def,inner_smul_left] using (h y s).const_mul (conj c)

omit [InnerProductSpace ℂ H] in
theorem Bounded.add (h : Bounded ψ) (g : Bounded φ) : Bounded (ψ+φ) := by
  obtain ⟨C,u,c⟩ := h
  obtain ⟨K,v,k⟩ := g
  exact ⟨C+K,by positivity,fun t => (norm_add_le (ψ t) (φ t)).trans (add_le_add (c t) (k t))⟩

theorem Bounded.smul (h : Bounded ψ) (c : ℂ) : Bounded (c • ψ) := by
  obtain ⟨C,u,v⟩ := h
  refine ⟨‖c‖*C,by positivity,fun t => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (v t) (norm_nonneg _)

theorem Weak.strong (h : Weak B ψ) (d : Dense (D : Set H)) {C : ℝ} (w : ∀ t, ‖ψ t‖ = C) :
    Continuous ψ := by
  have c (y : D) : Continuous (fun t => dist (ψ t) y.val) := by
    have a : Continuous (fun t => ⟪ψ t,y.val⟫_ℂ) :=
      continuous_iff_continuousAt.mpr fun t => (h y t).continuousAt
    have b : Continuous (fun t => dist (ψ t) y.val ^ 2) := by
      simp_rw [dist_eq_norm_sub,norm_sub_sq (𝕜 := ℂ),w]
      exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp a))).add
        continuous_const
    simpa only [Real.sqrt_sq (dist_nonneg (x := _) (y := _))] using b.sqrt
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨y,k⟩ := d.denseRange_subtypeVal.exists_dist_lt (ψ t) (half_pos e)
  change dist (ψ t) y.val < ε/2 at k
  filter_upwards [(c y).continuousAt.eventually (gt_mem_nhds k)] with s hs
  have v := dist_triangle_right (ψ s) (ψ t) y.val
  exact v.trans_lt (by linarith only [k,show dist (ψ s) y.val < ε/2 from hs])

structure System (B : ℝ → Module.End ℂ D) : Prop extends Law B where
  dense : Dense (D : Set H)
  tests : UniformTests B

variable [CompleteSpace H]

namespace System
variable (p : System B)

def motion (s : ℝ) (x : H) := (exists_weak p.toLaw s x p.dense).choose

theorem initial (s : ℝ) (x : H) : p.motion s x s = x :=
  (exists_weak p.toLaw s x p.dense).choose_spec.1

theorem weak (s : ℝ) (x : H) : Weak B (p.motion s x) :=
  (exists_weak p.toLaw s x p.dense).choose_spec.2.1

theorem short (s : ℝ) (x : H) (t : ℝ) : ‖p.motion s x t‖ ≤ ‖x‖ :=
  (exists_weak p.toLaw s x p.dense).choose_spec.2.2 t

theorem bounded (s : ℝ) (x : H) : Bounded (p.motion s x) :=
  ⟨‖x‖,norm_nonneg _,p.short s x⟩

theorem identify (s : ℝ) (h : Weak B ψ) (b : Bounded ψ) {x : H} (e : ψ s = x) :
    ψ = p.motion s x := h.unique (p.weak _ _) p.tests b (p.bounded _ _) (e.trans (p.initial _ _).symm)

theorem compose (s u : ℝ) (x : H) : p.motion u (p.motion s x u) = p.motion s x :=
  (p.identify u (p.weak s x) (p.bounded _ _) rfl).symm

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
    have e := p.identify s ((p.weak s x).add (p.weak s y))
      ((p.bounded _ _).add (p.bounded _ _)) (x := x+y) (by rw [Pi.add_apply,p.initial,p.initial])
    exact congrFun e.symm t
  map_smul' c x := by
    have e := p.identify s ((p.weak s x).smul c) ((p.bounded _ _).smul c)
      (x := c • x) (by rw [Pi.smul_apply,p.initial])
    exact congrFun e.symm t
  norm_map' x := p.norm s x t

theorem strong (s : ℝ) (x : H) : Continuous (fun t => p.evolve s t x) :=
  (p.weak s x).strong p.dense (p.norm s x)

theorem composable (s u t : ℝ) (x : H) :
    p.evolve u t (p.evolve s u x) = p.evolve s t x :=
  congrFun (p.compose s u x) t

end System
end
end Theory.Galerkin
