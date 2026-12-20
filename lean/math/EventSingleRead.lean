import math.EventSingleCurve

/-!
# Neither member of the pair identifies a general launch tide

These settings have a fixed momentum shift at the output. The
shifted input probability always has a strictly decreasing initial
segment. The base probability does too when the launch tide is
smaller than one in probe units.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open Matrix JacobiEvolution Coupled
open scoped Matrix.Norms.Operator

variable {m : ℕ} [NeZero m] (F : Tidal m) (i : Fin m)

def spread (t : ℝ) := F.width 0 t i i
def kicked (t : ℝ) := spread F i t + 1 + 2*coordinate i F t

theorem displayed :
    (fun t => (measure F i t).1) = probability (spread F i) ∧
    (fun t => (measure F i t).2) = probability (kicked F i) := by
  constructor <;> funext t <;>
    simp only [measure,sample_eq,encode,probability,kicked,spread,row_norm F i,coordinate]

theorem spread_rate (t : ℝ) : HasDerivAt (spread F i) (2*F.cross 0 t i i) t := by
  have u := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (F.width_rate 0 t) i i
  simpa only [two_mul,Matrix.add_apply,Matrix.transpose_apply] using! u

theorem spread_rises (a : F.K 0 i i < 1) : Rises (spread F i) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun t => (spread_rate F i t).continuousAt),?_⟩
  obtain ⟨w,c,s⟩ := F.start 0
  let f (t : ℝ) := F.cross 0 t i i
  have q : f 0 = 0 := by simp [f,c]
  have d : HasDerivAt f (1-F.K 0 i i) 0 := by
    have v := (Raychaudhuri.hasDerivAt_matrix_iff _ _ _).mp (F.cross_rate 0 0) i i
    simpa only [s,w,mul_one,Matrix.sub_apply,one_apply_eq] using! v
  have b := (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually
    (eventually_gt_nhds (sub_pos.mpr a))
  filter_upwards [b,self_mem_nhdsWithin] with t k c
  rw [slope_def_field,q,sub_zero,sub_zero] at k
  rw [(spread_rate F i t).deriv]
  exact mul_pos two_pos ((div_pos_iff_of_pos_right c).mp k)

theorem kick_rate (t : ℝ) : HasDerivAt (kicked F i)
    (2*F.cross 0 t i i+2*speed i F t) t :=
  ((spread_rate F i t).add_const _).add ((rate i F t).const_mul _)

theorem kick_rises : Rises (kicked F i) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun t => (kick_rate F i t).continuousAt),?_⟩
  have c : Continuous (fun t => F.cross 0 t i i) :=
    (continuous_iff_continuousAt.mpr fun t => (F.cross_rate 0 t).continuousAt).matrix_elem i i
  have b := (c.const_mul 2).add ((speed_cont i F).const_mul 2)
  have u : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 2*F.cross 0 t i i + 2*speed i F t :=
    b.continuousAt (x:=0) |>.eventually (eventually_gt_nhds
      (show 0 < 2*F.cross 0 0 i i + 2*speed i F 0 by simp [(F.start 0).2.1,(start i F).2]))
  filter_upwards [u.filter_mono nhdsWithin_le_nhds] with t k
  rw [(kick_rate F i t).deriv]
  exact k

variable (G : Tidal m) (j : Fin m)

theorem alone_base (a : F.K 0 i i < 1) (b : G.K 0 j j < 1) :
    Coincide (fun t => (measure F i t).1) (fun t => (measure G j t).1) := by
  rw [(displayed F i).1,(displayed G j).1]
  exact coincide (spread_rises F i a) (spread_rises G j b)
    (by simp [spread,(F.start 0).1,(G.start 0).1])

theorem alone_shifted :
    Coincide (fun t => (measure F i t).2) (fun t => (measure G j t).2) := by
  rw [(displayed F i).2,(displayed G j).2]
  exact coincide (kick_rises F i) (kick_rises G j)
    (by simp [kicked,spread,(F.start 0).1,(G.start 0).1,(start i F).1,(start j G).1])

end
end Theory.EventGeometry.Crossing
