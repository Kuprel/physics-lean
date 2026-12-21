import math.PhotonStatisticsUncertainty
import math.PhotonStatisticsExtremes
import math.SymmetricMomentsAdjacentBound

/-!
# The exact threshold for distinguishing full count laws by four ratios

Above the threshold every positive distribution passing all the
adjacent tests is compatible on these reports. Below it some
distribution passes them all strictly and is still excluded.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {m a b j : ℕ} {s r δ : ℝ} {P : ℕ → ℝ}

theorem folded_spread {Z : ℝ} (u : 1 < r) (z : 0 < Z)
    (e : ∀ n, data P n = folded m r r n / Z) (v : j ≤ m) :
    halfSpread (data P) m j = foldedRatio r j := by
  have p := zero_lt_one.trans u
  have i : data P (m-j) = (1+r*r^j)/Z := by
    rw [e,folded,show m-(m-j)+(m-j-m) = j by omega]
  have k : data P (m+j) = (1+r*r^j)/Z := by
    rw [e,folded,show m-(m+j)+(m+j-m) = j by omega]
  have w : data P m = (1+r)/Z := by simp [e,folded]
  rw [halfSpread,i,k,w,← sq,sqrt_sq (by positivity),div_div_div_cancel_right₀ z.ne']
  rfl

theorem cutoff_lt (p : 0 < a) (q : a < b) : cutoff ((a:ℝ)/b) 1 < 1 := by
  have i : (a:ℝ) < b := by exact_mod_cast q
  have j : (0:ℝ) < a := by exact_mod_cast p
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
    ((div_lt_one (j.trans i)).mpr i)
  rw [cutoff,sqrt_one,Real.one_rpow,mul_one,div_lt_one (by norm_num)]
  rwa [Real.rpow_one] at h

theorem covers (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (t : tolerance δ ≤ cutoff ((a:ℝ)/b) (tolerance δ))
    (u : ∀ n, 0 < P n) (v : Adjacent (data P)) : explains P m a b δ := by
  have e : 0 < tolerance δ := div_pos (sub_pos.mpr q) (by positivity)
  have z : tolerance δ < 1 := by
    apply lt_of_le_of_ne ((div_le_one (by positivity : (0:ℝ) < 1+δ)).mpr (by linarith))
    intro w
    change tolerance δ = 1 at w
    rw [w] at t
    exact (cutoff_lt i j).not_ge t
  rw [describes i j k p q u]
  exact adjacent_compatible (fun n => mul_pos (by positivity) (u n)) v i j k.le e z t

theorem defeats (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (t : cutoff ((a:ℝ)/b) (tolerance δ) < tolerance δ) :
    ∃ P, HasSum P 1 ∧ (∀ n, 0 < P n) ∧ strict P ∧ ¬explains P m a b δ := by
  let s := tolerance δ
  let d := s-cutoff ((a:ℝ)/b) s
  have hd : 0 < d := sub_pos.mpr t
  let r := 2+2/d
  have w : 1 < r := by unfold r; linarith only [div_pos (by norm_num : (0:ℝ) < 2) hd]
  have hr := zero_lt_one.trans w
  obtain ⟨P,Z,o,l,z,e⟩ := normalize m w hr
  refine ⟨P,o,l,strict_of w hr z e,?_⟩
  rw [describes i j k p q l,folded_spread w z e (j.trans k).le,folded_spread w z e k.le]
  have h : 0 < s := div_pos (sub_pos.mpr q) (by positivity)
  have b : s ≤ 1 := (div_le_one (by positivity : (0:ℝ) < 1+δ)).mpr (by linarith)
  apply folded_reject i j h b t w
  change 2 < d*(2+2/d)
  rw [mul_add,mul_div_cancel₀ _ hd.ne']
  linarith

theorem sharp_tolerance (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1) :
    (∀ P, HasSum P 1 → (∀ n, 0 < P n) → Adjacent (data P) → explains P m a b δ) ↔
      tolerance δ ≤ cutoff ((a:ℝ)/b) (tolerance δ) := by
  constructor
  · intro h
    by_contra! t
    obtain ⟨P,w,x,y,z⟩ := defeats i j k p q t
    exact z (h P w x (fun n => (y n).le))
  exact fun t _ _ u v => covers i j k p q t u v

end
end Theory.PhotonStatistics
