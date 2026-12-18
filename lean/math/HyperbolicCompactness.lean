import math.HyperbolicGradient

/-!
# A common limit for all jets on every compact time interval

A single ultrafilter refining the tails selects all the pointwise limits.
Local Lipschitz bounds upgrade these to joint limits as the mesh and
the observation point vary together.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

def tails : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
instance : tails.NeBot := by unfold tails; infer_instance
theorem tails_le : tails ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

theorem limit_bounded {u : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ m in atTop, |u m| ≤ B) :
    Tendsto u tails (𝓝 (limUnder tails u)) := by
  have p : ↑(Ultrafilter.map u (Ultrafilter.of atTop)) ≤ 𝓟 (Icc (-B) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact (h.mono fun m hm => abs_le.mp hm).filter_mono tails_le
  obtain ⟨x,_,e⟩ := isCompact_Icc.ultrafilter_le_nhds _ p
  rw [Ultrafilter.coe_map] at e
  exact tendsto_nhds_limUnder ⟨x,e⟩

def Joint {E : Type} [TopologicalSpace E] (v : ℕ → Event → E) (g : Event → E) : Prop :=
  ∀ p, Tendsto (fun y : ℕ × Event => v y.1 y.2) (tails ×ˢ 𝓝 p) (𝓝 (g p))

namespace Joint

variable {E : Type} [PseudoMetricSpace E] {v : ℕ → Event → E} {g : Event → E}

theorem point (h : Joint v g) (p) : Tendsto (fun m => v m p) tails (𝓝 (g p)) :=
  (h p).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem continuous (h : Joint v g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro p
  refine Metric.continuousAt_iff'.mpr fun ε he => ?_
  obtain ⟨_,ha,_,hb,e⟩ := eventually_prod_iff.mp
    ((h p).eventually (Metric.ball_mem_nhds _ (half_pos he)))
  filter_upwards [hb] with x hx
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  exact le_of_tendsto ((h.point x).dist tendsto_const_nhds)
    (ha.mono fun m hm => (Metric.mem_ball.mp (e hm hx)).le)

theorem uniform (h : Joint v g) (p) : TendstoUniformlyOnFilter v g tails (𝓝 p) :=
  tendstoUniformlyOnFilter_iff_tendsto.mpr
    (((h.continuous.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds (h p)).mono_right
      (nhds_le_uniformity _))

end Joint

theorem joint_lipschitz {u : ℕ → Scalar} {g : Scalar}
    (h : ∀ p, Tendsto (fun m => u m p) tails (𝓝 (g p)))
    (hl : ∀ p, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ q ∈ Metric.ball p 1,
      ‖u m q - u m p‖ ≤ C*‖q-p‖) : Joint u g := by
  intro p
  obtain ⟨C,hc⟩ := hl p
  have l : Tendsto (fun y : ℕ × Event => ‖u y.1 y.2 - u y.1 p‖)
      (tails ×ˢ 𝓝 p) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun y : ℕ × Event => C*‖y.2-p‖) ?_
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    · simpa using (((tendsto_snd (f:=tails) (g:=𝓝 p)).sub (tendsto_const_nhds (x:=p))).norm.const_mul C)
    · filter_upwards [tendsto_fst.eventually (hc.filter_mono tails_le),
        tendsto_snd.eventually (Metric.ball_mem_nhds p zero_lt_one)] with y hy hp
      exact hy _ hp
  have d := (tendsto_zero_iff_norm_tendsto_zero.mpr l)
  simpa [Function.comp_def] using d.add ((h p).comp tendsto_fst)


namespace Refinement
variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι}
  {f : Vector ι} {a : ℝ} (V : Refinement K a A f)

def limit (w : Word) (i : ι) : Scalar :=
  fun p => limUnder tails (fun m => jet w (V.u m i) p)

theorem converges (ha : A.In K) (hf : ∀ i, Localized K (f i)) (hk : IsCompact K) (w i) :
    Joint (fun m => jet w (V.u m i)) (V.limit w i) := by
  refine joint_lipschitz (fun p => ?_) (V.lipschitz ha hf hk w i)
  obtain ⟨B,_,hb⟩ := V.jets ha hf hk w.length |p.1-a|
  exact limit_bounded (B:=B) (hb.mono fun m hm => hm p.1 le_rfl i w le_rfl p.2)

theorem vanishes (w : Word) (i : ι) :
    Joint (fun m => jet w (V.r m i)) 0 := by
  intro p
  apply tendsto_zero_iff_abs_tendsto_zero _ |>.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((mesh_tendsto.mono_left tails_le).comp tendsto_fst)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [tendsto_fst.eventually ((V.residual w.length (|p.1-a|+1)).filter_mono tails_le),
    tendsto_snd.eventually (Metric.ball_mem_nhds p zero_lt_one)] with y hy hp
  exact hy _ (time_in_ball hp a) i w le_rfl y.2.2

end Refinement

end
end Theory.Hyperbolic
