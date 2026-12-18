import math.RuelleLocality
import math.WordTensor

/-!
# Refining packets in one component of velocity

The one-particle input is an atomless spectral resolution of one velocity
component. Smooth inner cutoffs converge on each open band. No assumption
on the density of separated multiparticle products is needed.
-/
namespace Theory.Ruelle
open Filter Set DiagonalEnergy
open scoped Topology InnerProductSpace
noncomputable section

variable {I M : Type*}

def component (x : Velocity) := (x 0 + 1) / 2

def Inside (s : Set Velocity) (a b : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, a + r ≤ component x ∧ component x ≤ b - r

theorem Inside.apart {s u a b c d} (h : Inside s a b) (k : Inside u c d) (hbc : b ≤ c) :
    Apart s u := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨t, ht, k⟩ := k
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have h₁ := (h x hx).2
  have h₂ := (k y hy).1
  unfold component at h₁ h₂
  have h₃ := PiLp.norm_apply_le (y - x) (0 : Fin 3)
  rw [Real.norm_eq_abs] at h₃
  rw [dist_comm, dist_eq_norm]
  change |y 0 - x 0| ≤ _ at h₃
  linarith [(le_abs_self _).trans h₃]

/-- The cumulative projection uses the velocity coordinate rescaled to [0,1].
The range of the packet family is total on the one-particle space. -/
structure Bands (vel : I → Set Velocity) (v : I → Space M) where
  total : CyclicIsometry.Total v
  orth : ∀ i j, Apart (vel i) (vel j) → ⟪v i, v j⟫_ℂ = 0
  below : I → ℝ → Space M
  cont : ∀ i, Continuous (below i)
  start : ∀ i, below i 0 = 0
  stop : ∀ i, below i 1 = v i
  cutoff : ∀ i a b, a < b → ∃ f : ℕ → I, (∀ n, vel (f n) ⊆ vel i ∧ Inside (vel (f n)) a b) ∧
    Tendsto (fun n => v (f n)) atTop (𝓝 (below i b - below i a))

def grid (n k : ℕ) : ℝ := k / (n : ℝ)

theorem grid_next {n : ℕ} (hn : 0 < n) (k : ℕ) : grid n k < grid n (k+1) := by
  unfold grid
  gcongr
  exact Nat.lt_succ_self k

theorem grid_le {n k j : ℕ} (h : k ≤ j) : grid n k ≤ grid n j := by
  unfold grid
  gcongr

namespace Bands
variable {vel : I → Set Velocity} {v : I → Space M} (B : Bands vel v)

def block (i : I) (n k : ℕ) := B.below i (grid n (k+1)) - B.below i (grid n k)

theorem sum (i : I) {n : ℕ} (hn : 0 < n) : ∑ k ∈ Finset.range n, B.block i n k = v i := by
  unfold block
  rw [Finset.sum_range_sub (fun k => B.below i (grid n k))]
  simp [grid, hn.ne', B.start, B.stop]

theorem small (i : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ k ∈ Finset.range n, ‖B.block i n k‖ ≤ ε := by
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    (B.cont i).continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m+1, Nat.succ_pos _, ?_⟩
  have mem (k : ℕ) (hk : k ≤ m+1) : grid (m+1) k ∈ Icc (0 : ℝ) 1 := by
    unfold grid
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [block, ← dist_eq_norm]
  apply le_of_lt (hd _ (mem _ h) _ (mem _ h.le) ?_)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (grid_next (Nat.succ_pos _) k))]
  simpa [grid, add_div] using hm

theorem lift_pair {E : Type*} [NormedAddCommGroup E] (a b : I) {n : ℕ} (hn : 0 < n)
    (F : Space M → Space M → E) (hc : Continuous (fun p : Space M × Space M => F p.1 p.2))
    (hz : ∀ i j, vel i ⊆ vel a → vel j ⊆ vel b → Apart (vel i) (vel j) → F (v i) (v j) = 0)
    {k j : ℕ} (hne : k ≠ j) : F (B.block a n k) (B.block b n j) = 0 := by
  obtain ⟨u, hu, ht⟩ := B.cutoff a _ _ (grid_next hn k)
  obtain ⟨w, hw, hs⟩ := B.cutoff b _ _ (grid_next hn j)
  apply tendsto_nhds_unique ((hc.tendsto _).comp (ht.prodMk_nhds hs))
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun l => ?_)
  symm
  apply hz _ _ (hu l).1 (hw l).1
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hu l).2.apart (hw l).2 (grid_le h)
  · exact ((hw l).2.apart (hu l).2 (grid_le h)).symm

theorem orthogonal (a : I) {n : ℕ} (hn : 0 < n) {k j : ℕ} (hne : k ≠ j) :
    ⟪B.block a n k, B.block a n j⟫_ℂ = 0 :=
  B.lift_pair a a hn (inner ℂ) (by fun_prop) (fun i l _ _ => B.orth i l) hne

end Bands
end
end Theory.Ruelle
