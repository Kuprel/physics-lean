import Mathlib
import math.Irreducible

/-!
# A thermal bound from the two-temperature modular identity

The index labels states individually, so multiplicities are counted. The
chiral energies are cylinder energies after the Casimir shift. Assume a
joint vacuum, a lower bound in each sector, convergence at all positive
temperatures and the modular S identity with independent left and right
inverse temperatures. No factorization of the spectrum is required.
-/

namespace Theory.ModularSpectrum
noncomputable section
open Real

def dual (b : ℝ) := 4*π^2 / b
def scale (c : ℝ) := π^2*c/6

variable {ι : Type*} {c : ℝ}

def weight (p q : ι → ℝ) (b d : ℝ) (i : ι) := exp (-b*p i - d*q i)
def partition (p q : ι → ℝ) (b d : ℝ) := ∑' i, weight p q b d i

structure Spectrum (ι : Type*) (c : ℝ) where
  p : ι → ℝ
  q : ι → ℝ
  positive : 0 < c
  floor : ∀ i, -c/24 ≤ p i ∧ -c/24 ≤ q i
  vac : ι
  ground : p vac = -c/24 ∧ q vac = -c/24
  finite : ∀ b d, 0 < b → 0 < d → Summable (weight p q b d)
  modular : ∀ b d, 0 < b → 0 < d →
    partition p q b d = partition p q (dual b) (dual d)

namespace Spectrum

variable (S : Spectrum ι c)

def cost := log (partition S.p S.q 1 1)

theorem vacuum {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    exp ((b+d)*c/24) ≤ partition S.p S.q b d := by
  have h := (S.finite b d hb hd).le_tsum S.vac (fun _ _ => (exp_pos _).le)
  rw [weight,S.ground.1,S.ground.2] at h
  exact le_trans (le_of_eq (congrArg Real.exp (by ring))) h

theorem one : 1 ≤ partition S.p S.q 1 1 :=
  (one_le_exp_iff.mpr (by have := S.positive;positivity)).trans (S.vacuum one_pos one_pos)

theorem cost_nonneg : 0 ≤ S.cost := log_nonneg S.one

/-- At low temperature factor out the vacuum and dominate the remaining
terms by one fixed convergent partition function. -/
theorem cold {b d : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ d) :
    partition S.p S.q b d ≤ exp ((b+d)*c/24 + S.cost) := by
  have h := S.finite 1 1 one_pos one_pos
  rw [exp_add,cost,exp_log (one_pos.trans_le S.one),partition,partition,← h.tsum_mul_left]
  refine (S.finite b d (one_pos.trans_le hb) (one_pos.trans_le hd)).tsum_le_tsum
    (fun i => ?_) (h.mul_left _)
  simp only [weight,← exp_add,exp_le_exp]
  have hp := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (S.floor i).1)
  have hq := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (S.floor i).2)
  linarith [S.positive]

theorem hot {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hb' : b ≤ 4*π^2) (hd' : d ≤ 4*π^2) :
    exp (scale c/b + scale c/d) ≤ partition S.p S.q b d ∧
    partition S.p S.q b d ≤ exp (scale c/b + scale c/d + S.cost) := by
  have h (x : ℝ) (hx : 0 < x) (hm : x ≤ 4*π^2) : 1 ≤ dual x := by
    rw [dual,le_div_iff₀ hx,one_mul]
    exact hm
  have u := h b hb hb'
  have v := h d hd hd'
  rw [S.modular b d hb hd,show scale c/b + scale c/d = (dual b + dual d)*c/24 by
    unfold scale dual;ring]
  exact ⟨S.vacuum (one_pos.trans_le u) (one_pos.trans_le v),S.cold u v⟩

end Spectrum

end
end Theory.ModularSpectrum
