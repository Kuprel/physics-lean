import math.AdaptedCurvature
import math.EinsteinFromNull
import math.GaussianTides

/-!
# Gaussian probes on local null geodesics

Solve the metric initial value problem with a calibrated frame at an event.
Only the germ of the projected curvature is used. A continuous extension
provides the global domain required by the Weyl propagator.
-/

namespace Theory.EinsteinGeometry.NullPacket
noncomputable section
open Matrix Curvature RayTransport RayBundle Raychaudhuri Horizon Filter Topology
open JacobiEvolution (Tidal)
open scoped Matrix.Norms.Operator

/-- The path satisfies the chart geodesic, parallel transport and deviation
equations near zero. Its screen supplies the actual force there. -/
def Launch (g q : Field) (x k : Pt) (F : Tidal 2) : Prop :=
  ∃ γ : Path, pos γ 0 = x ∧ vel γ 0 = k ∧ Calibrated (atPoint g x) (γ 0).2.1 ∧
    Moves g q (Rays.LC g q) γ ∧ ∀ᶠ t in 𝓝 (0 : ℝ), F.K t = K g (Rays.LC g q) γ t

private theorem continuous_path {g q : Field} {Γ : Conn} {γ : Path} (h : Moves g q Γ γ) :
    ∃ δ : Path, Continuous δ ∧ δ =ᶠ[𝓝 (0 : ℝ)] γ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  let c := fun t : ℝ => max (-(r/2)) (min (r/2) t)
  have hc : Continuous c := by unfold c; fun_prop
  refine ⟨γ ∘ c,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro t
    have ht : c t ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))⟩
    exact (show HasDerivAt γ (rhs g q Γ (γ (c t))) (c t) from sub ht).continuousAt.comp
      (hc.continuousAt)
  · filter_upwards [Ioo_mem_nhds (by linarith : -(r/2) < 0)
      (by linarith : 0 < r/2)] with t ht
    simp only [Function.comp_apply, c, min_eq_right ht.2.le, max_eq_right ht.1.le]

private theorem continuous_projection (g : Field) (Γ : Conn) {γ : Path} (h : Continuous γ) :
    Continuous (K g Γ γ) := by
  have s (f : SmoothFn 4) : Continuous (fun t => ev (pos γ t) f) :=
    (smooth_contDiff f).continuous.comp h.fst
  have v (i : Fin 4) : Continuous (fun t => vel γ t i) :=
    (continuous_apply i).comp ((continuous_apply 0).comp h.snd.fst)
  have e (a : Fin 2) (i : Fin 4) : Continuous (fun t => side γ a t i) := by
    have f (j : Fin 4) : Continuous (fun t => (γ t).2.1 j i) :=
      (continuous_apply i).comp ((continuous_apply j).comp h.snd.fst)
    fin_cases a
    · exact f 2
    · exact f 3
  apply continuous_matrix
  intro i j
  simp only [K,screenTidal,of_apply,tidalForm,rm,LightSheets.atEvent]
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((e _ _).mul (e _ _)).mul ?_
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((s _).mul (v _)).mul (v _)

variable {g q : Field} (hg : gᵀ = g) (hi : g * q = 1)

include hg hi in
theorem launch {x : Pt} {E : Null.Form 3} (fr : Null.Frame ((point x).mapMatrix g) E)
    (i : Null.Label 3) : ∃ F : Tidal 2, Launch g q x (Null.directions E i) F := by
  have eta_eq : Null.metric 3 = eta := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Null.metric, eta]
  have light : IsLightRay (Null.ray i) := by
    rw [IsLightRay, ← eta_eq]
    exact congrFun (Null.null (n := 3)) i
  obtain ⟨l,e,he⟩ := exists_screenFrame light (Null.nonzero i)
  let A := basis (Null.ray i) l e
  let B : Axes := fun j => E *ᵥ A j
  have cal : Calibrated (atPoint g x) B := by
    intro a b
    change (E *ᵥ A a) ⬝ᵥ (((point x).mapMatrix g) *ᵥ (E *ᵥ A b)) = _
    have h : Eᵀ * (point x).mapMatrix g * E = eta := fr.trans eta_eq
    have eq := initially he a b
    change A a ⬝ᵥ (eta *ᵥ A b) = _ at eq
    rw [← h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Eᵀ, vecMul_transpose] at eq
    exact eq
  obtain ⟨γ,start,moves⟩ := local_solution g q (Rays.LC g q) x B
  obtain ⟨δ,cδ,agree⟩ := continuous_path moves
  let F : Tidal 2 := {
    K := K g (Rays.LC g q) δ
    cont := continuous_projection _ _ cδ
    symm t := by
      have a := curvature_symmetries (δ t).2.1 (Rays.symmetries hg hi (pos δ t))
      have b := LightSheets.tidal_symm a
      rw [adapted_tidal] at b
      exact b }
  refine ⟨F, γ, ?_, ?_, ?_, moves, ?_⟩
  · rw [pos,start]; rfl
  · rw [vel,frame,start]; rfl
  · rw [start]; exact cal
  · filter_upwards [agree] with t ht
    change K g (Rays.LC g q) δ t = _
    simp only [K, pos, vel, frame, side, ht]

include hg hi in
theorem trace_at_launch {x k : Pt} {F : Tidal 2} (h : Launch g q x k F) :
    (F.K 0).trace = quad (ric (Rays.LC g q) x) k := by
  obtain ⟨γ,px,vk,cal,_,e⟩ := h
  have a := curvature_symmetries (γ 0).2.1 (Rays.symmetries hg hi x)
  have b := LightSheets.screen_trace a
  rw [adapted_tidal, adapted_ricci cal hi, adapted_energy] at b
  rw [e.self_of_nhds,K,px,← vk]
  exact b

end
end Theory.EinsteinGeometry.NullPacket
