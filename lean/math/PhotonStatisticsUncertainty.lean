import math.PhotonStatisticsIntervals
import math.SymmetricMomentsDistortion
import math.SymmetricMomentsAdjacent

/-!
# Applying independent relative errors to four reported ratios

The individual probabilities may occur in more than one ratio.
These are error intervals for the reports.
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

variable {X Y U V : ℝ}

def tolerance (δ : ℝ) := (1-δ)/(1+δ)

def uncertainty (m a b : ℕ) (δ X Y U V : ℝ) :=
  ∃ x ∈ Icc ((1-δ)*X) ((1+δ)*X), ∃ y ∈ Icc ((1-δ)*Y) ((1+δ)*Y),
    ∃ u ∈ Icc ((1-δ)*U) ((1+δ)*U), ∃ v ∈ Icc ((1-δ)*V) ((1+δ)*V),
      possible m a b x y u v

def bar (p : 0 ≤ δ) (q : δ < 1) (u : 0 < X) : Band where
  lo := (1-δ)*X
  hi := (1+δ)*X
  pos := mul_pos (sub_pos.mpr q) u
  order := mul_le_mul_of_nonneg_right (by linarith only [p]) u.le

theorem quotient_bar (p : 0 ≤ δ) (q : δ < 1) (u : 0 < X) (v : 0 < Y) :
    ((bar p q u).quotient (bar p q v)).carrier =
    Icc (tolerance δ*(X/Y)) (X/Y/tolerance δ) := by
  unfold Band.carrier Band.quotient bar tolerance
  congr 1 <;> field_simp

theorem error_test (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (x : 0 < X) (y : 0 < Y) (u : 0 < U) (v : 0 < V) :
    uncertainty m a b δ X Y U V ↔ nearby a b (tolerance δ) (X/Y) (U/V) := by
  rw [show uncertainty m a b δ X Y U V = SymmetricMoments.compatible
    (bar p q x) (bar p q y) (bar p q u) (bar p q v) (possible m a b) from rfl,
    intervals i j k,← rectangle (by exact_mod_cast i) (by exact_mod_cast j)]
  simp only [quotient_bar,nearby]

def explains (P : ℕ → ℝ) (m a b : ℕ) (δ : ℝ) :=
  uncertainty m a b δ (data P (m-a)/data P (m-b)) (data P (m+b)/data P (m+a))
    (data P m/data P (m-b)) (data P (m+b)/data P m)

theorem two_ratios {M : ℕ → ℝ} (r : ∀ i, 0 < M i) (m a b : ℕ) :
    (M (m-a)/M (m-b))/(M (m+b)/M (m+a)) =
      (halfSpread M m a)^2/(halfSpread M m b)^2 ∧
    (M m/M (m-b))/(M (m+b)/M m) = 1/(halfSpread M m b)^2 := by
  have e (i j) : 0 < M i * M j := mul_pos (r i) (r j)
  have u := r (m-a)
  have v := r (m+a)
  have w := r (m-b)
  have x := r (m+b)
  have y := r m
  simp only [halfSpread,div_pow,sq_sqrt (e _ _).le]
  constructor <;> field_simp

theorem describes (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (x : ∀ n, 0 < P n) :
    explains P m a b δ ↔ nearby a b (tolerance δ)
      ((halfSpread (data P) m a)^2/(halfSpread (data P) m b)^2)
      (1/(halfSpread (data P) m b)^2) := by
  have v (n) : 0 < data P n := mul_pos (by positivity) (x n)
  rw [explains,error_test i j k p q (div_pos (v _) (v _)) (div_pos (v _) (v _))
    (div_pos (v _) (v _)) (div_pos (v _) (v _)),(two_ratios v m a b).1,(two_ratios v m a b).2]

end
end Theory.PhotonStatistics
