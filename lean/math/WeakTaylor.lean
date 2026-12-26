import Mathlib
import math.Irreducible

/-!
# Uniform fourth-order error for an even response near zero

Only four continuous derivatives at zero are needed. Restrict to the
segment from zero to the momentum. The operator norm of the fourth
derivative on a single ball controls all directions simultaneously.
-/
namespace Theory.WeakField
noncomputable section
open Set Filter Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {R C : ℝ}

def second (f : V → W) (k : V) := (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 k k

theorem second_scale (f : V → W) (t : ℝ) (k : V) :
    second f (t • k) = t^2 • second f k := by
  rw [second, second, map_smul, map_smul, _root_.smul_apply]
  module

def Control (f : V → W) (R C : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ R → ContDiffAt ℝ 4 f x ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C

theorem control (hf : ContDiffAt ℝ 4 f 0) :
    ∃ R > 0, Control f R (‖iteratedFDeriv ℝ 4 f 0‖ + 1) := by
  have hc := (hf.continuousAt_iteratedFDeriv (k := 4) (by norm_num)).norm
  have he := hf.eventually (by norm_num)
  have hb := hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (he.and hb)
  refine ⟨R, hR, fun x hx => ?_⟩
  have h := hr (x := x) (by simpa [Metric.mem_closedBall] using hx)
  exact ⟨h.1, h.2.le⟩

theorem along (L : ℝ →L[ℝ] V) {t : ℝ} (hf : ContDiffAt ℝ 4 f (L t))
    (n : ℕ) (hn : n ≤ 4) :
    iteratedDeriv n (f ∘ L) t = iteratedFDeriv ℝ n f (L t) (fun _ => L 1) := by
  let s := {x | ContDiffAt ℝ 4 f x}
  have hs : IsOpen s := isOpen_iff_mem_nhds.mpr fun x (hx : ContDiffAt ℝ 4 f x) =>
    hx.eventually (by norm_num)
  have hr : ContDiffOn ℝ 4 f s := fun _ hx => ContDiffAt.contDiffWithinAt hx
  have hu : UniqueDiffOn ℝ (L ⁻¹' s) := (hs.preimage L.continuous).uniqueDiffOn
  have hl : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
  have ht : L t ∈ s := hf
  have he := L.iteratedFDerivWithin_comp_right hr hs.uniqueDiffOn hu ht hl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hf.comp t L.contDiff.contDiffAt).of_le hl) ht,
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hf.of_le hl) ht] at he
  rw [iteratedDeriv_eq_iteratedFDeriv, he, ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem odd_at_zero {g : ℝ → W} (hg : Function.Even g) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n g 0 = 0 := by
  have he := iteratedDeriv_comp_neg n g 0
  rw [show (fun x => g (-x)) = g from funext hg, neg_zero, hn.neg_one_pow, neg_one_smul] at he
  have hz : (2 : ℝ) • iteratedDeriv n g 0 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero


theorem taylor_control (hc : Control f R C) (he : Function.Even f) {k : V} (hk : ‖k‖ ≤ R) :
    ‖f k - (f 0 + second f k)‖ ≤ C * ‖k‖^4 / 6 := by
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight k
  let g := f ∘ L
  have hL (t : ℝ) : L t = t • k := rfl
  have h₁ : L 1 = k := by simp [hL]
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖L t‖ ≤ R := by
    rw [hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hk
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 4 g t :=
    (hc _ (hp t ht)).1.comp _ L.contDiff.contDiffAt
  have ho : Function.Even g := by
    intro t
    simp only [g, Function.comp_apply, map_neg, he _]
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) (hn : n ≤ 4) :
      iteratedDerivWithin n g (Icc (0 : ℝ) 1) t = iteratedDeriv n g t :=
    iteratedDerivWithin_eq_iteratedDeriv hu ((hg t ht).of_le (by exact_mod_cast hn)) ht
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (3+1) g (Icc (0 : ℝ) 1) t‖ ≤ C * ‖k‖^4 := by
    obtain ⟨hx,hy⟩ := hc _ (hp t ht)
    rw [hd t ht 4 le_rfl, along L hx, h₁]
    · refine ((iteratedFDeriv ℝ 4 f (L t)).le_opNorm _).trans ?_
      simpa using mul_le_mul_of_nonneg_right hy (pow_nonneg (norm_nonneg k) 4)
    · exact le_rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h2 : iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ f) 0 k k := by
    rw [along L (hc _ (hp _ h0)).1 2 (by decide), map_zero, h₁, iteratedFDeriv_two_apply]
  have ht := taylor_mean_remainder_bound (n := 3)
    (f := g) (fun t h => (hg t h).contDiffWithinAt) (right_mem_Icc.mpr zero_le_one) hb
  rw [taylorWithinEval_succ _ 2, taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0,
    taylor_within_zero_eval, hd _ h0 1 (by decide), hd _ h0 2 (by decide), hd _ h0 3 (by decide),
    odd_at_zero ho (by decide : Odd 1), h2, odd_at_zero ho (by decide : Odd 3)] at ht
  norm_num [g, h₁, Nat.factorial] at ht
  simpa [second, one_div] using ht

end
end Theory.WeakField
