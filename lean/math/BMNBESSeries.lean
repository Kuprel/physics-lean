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

theorem pair_bound (hb : |Bethe.ratio w| ≤ b) {d c : ℝ}
    (h : |d| ≤ c) (p : Pair) : ‖profile x w p * d‖ ≤ major b p * c := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (profile_bound hb p) h (abs_nonneg _) (major_nonneg ((abs_nonneg _).trans hb) _)

theorem pair_sum (x : ℝ) (hw : 0 < w) {d : Pair → ℝ} {c : ℝ}
    (h : ∀ p, |d p| ≤ c) : Summable (fun p => profile x w p * d p) :=
  Summable.of_norm_bounded ((major_sum (abs_nonneg _) (Bethe.ratio_bound hw)).mul_right c)
    (fun p => pair_bound le_rfl (h p) p)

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

end
end Theory.PlaneWave.BES
