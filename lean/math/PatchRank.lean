import math.DropletRank
import math.LocalSourceRecovery
import math.PatchCyclicity

/-!
# Rank recovery in a spacetime patch

Agreement in any nonempty open set fixes the rank. For unequal ranks
there is a single real test shape in the set distinguishing the models
at every sufficiently small nonzero amplitude.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MatrixOscillator SpatialSource Filter Topology Set
open scoped ContDiff

variable {n m : ℕ} [NeZero n] [NeZero m]

def complexProfile (n : ℕ) (z : ℂ) : ℂ := ↑(scaled n z)

theorem profile_mean (n : ℕ) [NeZero n] :
    upper (complexProfile n) = mean (matrixBulk n) (empty n) := by
  funext p
  exact (extend_real (scaled n) p.1 (Real.exp p.2)).trans (bulk_pair n p).symm

theorem profile_norm (n : ℕ) (z : ℂ) : ‖complexProfile n z‖ ≤ 1 := by
  rw [complexProfile, Complex.norm_real]
  exact scaled_bound n z

theorem local_rank {p : Place}
    (e : mean (matrixBulk n) (empty n) =ᶠ[𝓝 p] mean (matrixBulk m) (empty m)) : n = m := by
  rw [← profile_mean, ← profile_mean] at e
  have c (j : ℕ) : Continuous (complexProfile j) := Complex.continuous_ofReal.comp (scaled_cont j)
  have f := recover_patch (c n) (c m) (profile_norm n) (profile_norm m) e
  have g : scaled n = scaled m := funext fun z => Complex.ofReal_injective (congrFun f z)
  exact profile_rank (congrArg upper g)

variable {S : Set (ℝ × Place)}

theorem local_rank_iff (hs : IsOpen S) (hne : S.Nonempty) :
    LocalAgreement S (matrixResponse n) (particleResponse m) ↔ n = m := by
  constructor
  · intro e
    rw [← funext (bulk_response m), funext (matrix_functional n), funext (matrix_functional m)] at e
    have h := local_mean hs (matrixBulk_cont n) (matrixBulk_cont m)
      (fixed_empty n) (fixed_empty m) e
    obtain ⟨⟨t,p⟩,hp⟩ := hne
    apply local_rank (p := p)
    have c : Continuous (fun q : Place => (t,q)) := continuous_const.prodMk continuous_id
    filter_upwards [(c.tendsto p) (hs.mem_nhds hp)] with q hq
    exact h (t,q) hq
  · rintro rfl g hg hk _
    exact (Eventually.of_forall fun _ => bulk_response _ _).frequently

theorem local_signal (hs : IsOpen S) (hne : S.Nonempty) (h : n ≠ m) :
    ∃ (g : ℝ × Place → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g), tsupport g ⊆ S ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), matrixResponse n (scale (realTest hg hk) z) ≠
        particleResponse m (scale (realTest hg hk) z) := by
  have q := mt (local_rank_iff hs hne).mp h
  unfold LocalAgreement at q
  push Not at q
  exact q

end
end Theory.Droplet
