import math.GalerkinStrongLimit

/-!
# Joint convergence in both times and the state

The approximations may move the initial end of the interval as well
as the final end. The convergence in norm is uniform on any compact
set of triples (initial time, final time, initial vector).
-/
namespace Theory.Galerkin.CompleteLaw
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped InnerProductSpace Uniformity

variable {J H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → D → H} (p : CompleteLaw B)
  {g : Filter Z} {s t : ℝ} {x : H} {a b : Z → ℝ} {f : Z → H}

theorem rebase {U : Z → ℝ → ℝ → H ≃ₗᵢ[ℂ] H}
    (compose : ∀ i c d e y, U i d e (U i c d y) = U i c e y)
    (v : Tendsto (fun i => U i s (a i) x) g (𝓝 x))
    {y : H} (u : Tendsto (fun i => U i s (b i) x) g (𝓝 y))
    (w : Tendsto f g (𝓝 x)) :
    Tendsto (fun i => U i (a i) (b i) (f i)) g (𝓝 y) := by
  have z : Tendsto (fun i => U i (a i) (b i) (f i) - U i s (b i) x) g (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have r := w.dist v
    rw [dist_self] at r
    refine r.congr fun i => ?_
    rw [← dist_eq_norm_sub,← compose i s (a i) (b i), (U i (a i) (b i)).isometry.dist_eq]
  simpa using z.add u

theorem vary (u : Tendsto a g (𝓝 s)) (v : Tendsto b g (𝓝 t)) (w : Tendsto f g (𝓝 x)) :
    Tendsto (fun i => p.evolve (a i) (b i) (f i)) g (𝓝 (p.evolve s t x)) := by
  have y := ((p.strong s x).tendsto s).comp u
  have k : p.evolve s s x = x := p.initial s x
  rw [k] at y
  exact rebase (U := fun _ : Z => p.evolve) (fun _ => p.composable) y
    (((p.strong s x).tendsto t).comp v) w

theorem continuous : Continuous (fun z : ℝ × ℝ × H => p.evolve z.1 z.2.1 z.2.2) :=
  continuous_iff_continuousAt.mpr fun _ => p.vary continuous_fst.continuousAt
    (continuous_fst.comp continuous_snd).continuousAt
    (continuous_snd.comp continuous_snd).continuousAt

variable [CompleteSpace H] {l : Filter J} {A : J → ℝ → Module.End ℂ D}
  (j : Joint l A B) (q : ∀ i, System (A i))
include j q

theorem vary_end {i : Z → J} (h : Tendsto i g l) (v : Tendsto b g (𝓝 t)) (s : ℝ) (x : H) :
    Tendsto (fun z => (q (i z)).evolve s (b z) x) g (𝓝 (p.evolve s t x)) := by
  have r : Varying A s x (fun k => (q k).motion s x) :=
    ⟨fun k => (q k).short _ _,fun k => (q k).initial _ _,fun k => (q k).weak _ _⟩
  change Tendsto (fun z => (q (i z)).motion s x (b z)) g (𝓝 (p.motion s x t))
  have k := (p.joint_motion j r t).comp (h.prodMk v)
  exact k

theorem vary_all {i : Z → J} (h : Tendsto i g l)
    (u : Tendsto a g (𝓝 s)) (v : Tendsto b g (𝓝 t)) (w : Tendsto f g (𝓝 x)) :
    Tendsto (fun z => (q (i z)).evolve (a z) (b z) (f z)) g (𝓝 (p.evolve s t x)) := by
  have y := p.vary_end j q h u s x
  have k : p.evolve s s x = x := p.initial s x
  rw [k] at y
  exact rebase (U := fun z => (q (i z)).evolve) (fun z => (q (i z)).composable)
    y (p.vary_end j q h v s x) w

theorem compact_windows {C : Set (ℝ × ℝ × H)} (k : IsCompact C) :
    TendstoUniformlyOn (fun i (z : ℝ × ℝ × H) => (q i).evolve z.1 z.2.1 z.2.2)
      (fun z => p.evolve z.1 z.2.1 z.2.2) l C := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k).mp
  apply TendstoLocallyUniformly.tendstoLocallyUniformlyOn
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  have y := (p.continuous.tendsto z).comp (tendsto_snd (f := l))
  have e := p.vary_all j q (tendsto_fst (g := 𝓝 z))
    ((continuous_fst.tendsto z).comp tendsto_snd)
    (((continuous_fst.comp continuous_snd).tendsto z).comp tendsto_snd)
    (((continuous_snd.comp continuous_snd).tendsto z).comp tendsto_snd)
  exact (y.prodMk_nhds e).mono_right (nhds_le_uniformity _)

end
end Theory.Galerkin.CompleteLaw
