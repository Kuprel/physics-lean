import math.MuonSpinors

/-!
# The spin-summed three-lepton matrix element

Compute both independent exterior products before summing over
the two incoming spin states with equal probabilities. The result
only depends on two invariant dot products.
-/
namespace Theory.MuonDecay
open Matrix WeakDoublet NeutralDecay
open scoped ComplexConjugate
noncomputable section

def sumPair (X Y : Mat) := ∑ i, ∑ j, ‖wedge (X.col i) (Y.col j)‖^2

def contract (A B : Mat) :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

theorem spin_trace (X Y : Mat) :
    (sumPair X Y : ℂ) = contract (X*Xᴴ) (Y*Yᴴ) := by
  simp only [sumPair,Complex.ofReal_add,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    contract,wedge,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.star_def,
    col_apply,map_sub,map_mul]
  ring

theorem contraction (p q : Four) :
    contract (left p) (left q) = ((2*pair p q:ℝ):ℂ) := by
  simp [contract,left,density,spatial,minkowski]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem spin_pair {p q : Four} {X Y : Mat} (hx : X*Xᴴ = left p) (hy : Y*Yᴴ = left q) :
    sumPair X Y = 2*pair p q := by
  apply Complex.ofReal_injective
  rw [spin_trace,hx,hy,contraction]

theorem square_amplitude (G : ℝ) (e b n p : Vec) :
    ‖amplitude G e b n p‖^2 = 32 * G^2 * ‖wedge e n‖^2 * ‖wedge b p‖^2 := by
  rw [factor]
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    RCLike.norm_conj,mul_pow,sq_abs,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- The incoming ensemble is unpolarized. -/
def averaged (G : ℝ) (X B N P : Mat) :=
  (∑ i, ∑ j, ∑ k, ∑ l,
    ‖amplitude G (X.col i) (B.col k) (N.col j) (P.col l)‖^2) / 2

theorem factor_sum (G : ℝ) (X B N P : Mat) :
    averaged G X B N P = 16*G^2 * sumPair X N * sumPair B P := by
  simp only [averaged,square_amplitude,sumPair,← Finset.mul_sum,← Finset.sum_mul]
  ring

def squared (G m : ℝ) (e b n : Four) :=
  averaged G (massless e) (massless b) (massless n) (incoming m)

theorem spin_sum (G : ℝ) {m : ℝ} (hm : 0 ≤ m) {e b n : Four}
    (he : shell e) (hb : shell b) (hn : shell n) :
    squared G m e b n = 64*G^2 * pair b (rest m) * pair e n := by
  rw [squared,factor_sum,spin_pair (massless_sum he) (massless_sum hn),
    spin_pair (massless_sum hb) (rest_sum hm)]
  ring

end
end Theory.MuonDecay
