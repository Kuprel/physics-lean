import math.OverlapLines
import math.OverlapWindow

/-!
# Counting levels for all nearby fits

The threshold in T works simultaneously for every smaller dimension,
every pair of spectra and every choice of transition weights.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

variable {L U : ℝ}

def Tracks (F : ℝ → ℝ) (L U T : ℝ) :=
  ∀ i < n, F (R.a i) ≤ U*decay (R.line i (R.a i)) T ∧
    L*decay (R.line i (R.b i)) T ≤ F (R.b i) ∧
    F (R.a (i+1)) ≤ U*decay (R.line i (R.a (i+1))) T

theorem small_at_first (U : ℝ) :
    ∀ᶠ T in atTop, U*decay (R.line 0 (R.a 0)) T < R.lowEnd 0 T ^ R.a 0 := by
  have j : (R.A 0+R.D 0+2)*R.a 0 < R.line 0 (R.a 0) := by
    unfold line
    linarith only [R.start]
  filter_upwards [smaller U j zero_lt_one] with T k
  rw [one_mul,← power_exp] at k
  exact k

theorem windows (d : ℕ) (q : 0 < L) (U : ℝ) :
    ∀ᶠ T in atTop, ∀ F, R.Tracks F L U T →
      ∀ i : Fin n, Certified F d (R.lowEnd i T) (R.highEnd i T) := by
  have e : ∀ᶠ T in atTop, ∀ i : Fin n, ∀ F : ℝ → ℝ,
      F (R.a i) ≤ U*decay (R.line i (R.a i)) T →
      L*decay (R.line i (R.b i)) T ≤ F (R.b i) →
      F (R.a (i+1)) ≤ U*decay (R.line i (R.a (i+1))) T →
      Certified F d (R.lowEnd i T) (R.highEnd i T) := by
    rw [eventually_all]
    intro i
    have z := R.steps i i.isLt
    exact window_eventually d (R.A i) (R.D i) U (R.inside i.isLt.le).1
      z.1 z.2 (R.inside i.isLt).2 q
  filter_upwards [e] with T f
  intro F h i
  obtain ⟨a,b,c⟩ := h i i.isLt
  exact f i F a b c

universe u

theorem exclusion (h : 0 < n) (p : 0 < L) (U : ℝ) :
    ∀ᶠ T in atTop, ∀ F, R.Tracks F L U T → ∀ (ι : Type u) [Fintype ι],
      Spectrum ι F → n+2 ≤ Fintype.card ι := by
  have m : ∀ᶠ T in atTop, ((n+1:ℕ):ℝ)*exp (-T) < 1 := by
    have f := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((n+1:ℕ):ℝ)
    rw [mul_zero] at f
    exact f.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0:ℝ),R.small_at_first U,R.windows (n+1) p U,m]
    with T y z w s
  intro F b ι _ D
  by_contra! no
  have l : R.lowEnd 0 T ≤ exp (-T) := (R.low_le h y).trans (R.high_le h y)
  refine exclude D (by omega : Fintype.card ι ≤ n+1) (by rw [Fintype.card_fin]; omega)
    R.first.le (exp_pos _).le l ((b 0 h).1.trans_lt z) s (w F b) ?_
    (fun i => R.first_le i.isLt y) (fun i => R.high_le i.isLt y)
  intro i j ne
  rcases lt_or_gt_of_ne ne with a|a
  · exact Or.inl (R.ordered a j.isLt.le y)
  exact Or.inr (R.ordered a i.isLt.le y)

end Orders

end
end Theory.OverlapDimension.Bands
