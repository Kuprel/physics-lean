import math.EventExchangeCount
import math.EventExchangeArea

/-!
# State growth forced by a comparison of probabilities

The comparison uses the ratio of spontaneous emission to net
absorption. It need only hold in the limit. No entropy, dimension
ratio or area appears in the comparison hypothesis.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

structure States where
  count : ℕ → ℕ
  pos : ∀ n, 0 < count n
  U : ∀ n, Scatter (count n) (count (n+1))
  signal : ∀ n, 0 < (U n).emit

namespace States
variable (S : States) {G : ℝ} (L : Ladder G)

def entropy (n : ℕ) := log (S.count n)
def odds (n : ℕ) := (S.U n).absorb/(S.U n).emit
def net (n : ℕ) := ((S.U n).absorb - (S.U n).emit)/(S.U n).emit

theorem count_ratio (n) : S.odds n = S.count (n+1) / (S.count n:ℝ) :=
  (S.U n).ratio (S.pos n) (S.pos (n+1)) (S.signal n)

theorem net_eq (n) : S.net n = S.odds n - 1 := by
  rw [net,odds,sub_div,div_self (S.signal n).ne']

theorem readable (n) : step S.entropy n = log (S.odds n) :=
  ((S.U n).sizes (S.pos n) (S.pos (n+1)) (S.signal n)).symm

theorem increments {n m : ℕ} (h : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, log (S.odds k) = S.entropy m - S.entropy n := by
  simp_rw [← S.readable,step]
  exact Finset.sum_Ico_sub _ h

/-- A comparison of signals. The number t is the late-time
outgoing occupation divided by the transmitted fraction. -/
def Agrees (t : ℕ → ℝ) := Tendsto (fun n => S.net n*t n) atTop (𝓝 1)

def Thermal (L : Ladder G) (t : ℕ → ℝ) := ∀ n, t n = 1/(exp (L.z n)-1)

theorem local_slope {t : ℕ → ℝ} (r : S.Agrees t) (w : Thermal L t) :
    Tendsto (fun n => step S.entropy n/L.z n) atTop (𝓝 1) := by
  apply (stable L.z_pos r).congr
  intro n
  have k := (sub_pos.mpr (one_lt_exp_iff.mpr (L.z_pos n))).ne'
  rw [w,mul_assoc,one_div,inv_mul_cancel₀ k,mul_one,S.net_eq,S.readable]
  congr 2
  ring

theorem quarter {t : ℕ → ℝ} (r : S.Agrees t) (w : Thermal L t) :
    Tendsto (fun n => log (S.count n)/(L.area n/G)) atTop (𝓝 (1/4)) :=
  L.assemble (S.local_slope L r w)

end States

end
end Theory.EventGeometry.Entropy
