import math.BMNBESMajorant

/-!
# Convergence and continuous extension in the coupling and both kinematic parameters
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology

def divided (h : ℝ) (p : Pair) := coeff h (lower p) p.2 / h
def waveTerm (h x w : ℝ) (p : Pair) := profile x w p * divided h p
def series (h x w : ℝ) := ∑' p, waveTerm h x w p
def extra (h x w : ℝ) := -2 * Bethe.ratio w / sinc x * series h x w
def phase (h x w : ℝ) := x*(w-1)*extra h x w

variable {b h x w : ℝ} {α : Type*} {l : Filter α} {H X W : α → ℝ}

theorem divided_bound (h : ℝ) (p : Pair) :
    |divided h p| ≤ weakConstant*h^2 := by
  by_cases z : h = 0
  · simp [z,divided]
  rw [divided,abs_div,div_le_iff₀ (abs_pos.mpr z)]
  apply (weak_bound (lower_pos p) _ h).trans_eq
  rw [pow_succ, sq_abs, mul_assoc]

theorem divided_cont (p : Pair) : Continuous (fun h => divided h p) := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  by_cases z : h = 0
  · subst h
    rw [ContinuousAt,show divided 0 p = 0 by simp [divided],
      tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have t : Tendsto (fun h : ℝ => weakConstant*h^2) (𝓝 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun v : ℝ => v) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).const_mul weakConstant
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => norm_nonneg _) (fun _ => by rw [Real.norm_eq_abs]; exact divided_bound _ _)
  exact (coeff_cont _ _).continuousAt.div continuousAt_id z

theorem pair_bound (hb : |Bethe.ratio w| ≤ b) {d c : ℝ}
    (h : |d| ≤ c) (p : Pair) : ‖profile x w p * d‖ ≤ major b p * c := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (profile_bound hb p) h (abs_nonneg _) (major_nonneg ((abs_nonneg _).trans hb) _)

theorem pair_sum (x : ℝ) (hw : 0 < w) {d : Pair → ℝ} {c : ℝ}
    (h : ∀ p, |d p| ≤ c) : Summable (fun p => profile x w p * d p) :=
  Summable.of_norm_bounded ((major_sum (abs_nonneg _) (Bethe.ratio_bound hw)).mul_right c)
    (fun p => pair_bound le_rfl (h p) p)

theorem series_sum (h x : ℝ) (hw : 0 < w) :
    HasSum (waveTerm h x w) (series h x w) :=
  (pair_sum x hw (divided_bound h)).hasSum

theorem dominated {d : α → Pair → ℝ} {f : Pair → ℝ} {c : ℝ}
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w)
    (h : ∀ᶠ i in l, ∀ p, |d i p| ≤ c)
    (t : ∀ p, Tendsto (fun i => profile (X i) (W i) p * d i p) l (𝓝 (f p))) :
    Tendsto (fun i => ∑' p, profile (X i) (W i) p * d i p) l (𝓝 (∑' p, f p)) := by
  obtain ⟨y,hy,yt⟩ := exists_between (Bethe.ratio_bound hp)
  refine tendsto_tsum_of_dominated_convergence
    ((major_sum ((abs_nonneg _).trans hy.le) yt).mul_right c) t ?_
  filter_upwards [(ratio_limit hw hp).abs.eventually (ge_mem_nhds hy),h] with i hi a p
  exact pair_bound hi (a p) p

theorem series_limit (hh : Tendsto H l (𝓝 h)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) :
    Tendsto (fun i => series (H i) (X i) (W i)) l (𝓝 (series h x w)) := by
  refine dominated (X := X) (d := fun i => divided (H i)) (f := waveTerm h x w)
    (c := weakConstant*(h^2+1)) hw hp ?_ ?_
  · filter_upwards [(hh.pow 2).eventually (ge_mem_nhds (lt_add_one _))] with i hi p
    exact (divided_bound _ p).trans (mul_le_mul_of_nonneg_left hi weakConstant_pos.le)
  intro p
  exact (profile_limit hx hw hp p).mul (((divided_cont p).tendsto _).comp hh)

theorem extra_limit (hh : Tendsto H l (𝓝 h)) (hx : Tendsto X l (𝓝 x))
    (hw : Tendsto W l (𝓝 w)) (hp : 0 < w) (hs : sinc x ≠ 0) :
    Tendsto (fun i => extra (H i) (X i) (W i)) l (𝓝 (extra h x w)) :=
  (((ratio_limit hw hp).const_mul _).div ((continuous_sinc.tendsto _).comp hx) hs).mul
    (series_limit hh hx hw hp)

end
end Theory.PlaneWave.BES
