import math.MixedTree
import physics.BulkCorrelations

/-!
# A mixed fourth cumulant from an overlap of two sources

Keep the one-against-three smearing in the first two skeleton bounds.
On the part of the first source where its response is small, positivity
of the covariance bounds its overlap with the other source. The remaining
overlap forces a positive tree contribution.
-/
namespace Theory.MixedTree
open QuarticLattice QuarticGibbs StableTilt SecondGriffiths Finset
open PositiveSmear (w wp D)
open LatticeSkeleton (deficit four)
open SmearFourth (E Weak)
open PolynomialComparison (X)
open BulkCorrelations (Sample)
noncomputable section
variable {n : ℕ} {t M : ℝ} {f g : Site n → ℝ}

def loss (M : ℝ) := M^4 * UniformFourth.constant

theorem error (ht : Weak t) (a : Sample M f) (b : Sample M g) :
    24*t*tree t f g + connected t f g ≤ loss M*t^2 := by
  have q : smear f g (fun i j k l => 24*t * (∑ z, w n z * D t i z * D t z j * D t z k * D t z l) -
      deficit 1 t (w n) wp i j k l) ≤ smear f g (fun _ _ _ _ => UniformFourth.constant*t^2) :=
    mono b.pos fun i => mono a.pos fun j => mono a.pos fun k => mono a.pos fun l =>
      UniformFourth.estimate le_rfl ht.1.le ht.2.1 wp (fun _ => le_rfl) i j k l
  have z := averaged t f g
  have u := contractions ht.1.le f g
  unfold smear at q z u
  simp only [sub] at q
  rw [z,u,sub_neg_eq_add] at q
  refine q.trans ?_
  have v : 0 ≤ UniformFourth.constant := mul_nonneg (UniformFourth.price_nn zero_le_one)
    (mul_nonneg (by norm_num) TorusDecay.bpos.le)
  have r := mul_le_mul b.total
    (pow_le_pow_left₀ (sum_nonneg (s := univ) (fun i _ => a.pos i)) a.total 3)
    (pow_nonneg (sum_nonneg (fun i _ => a.pos i)) _) b.nn
  simp only [avg,← sum_mul]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right r (mul_nonneg v (sq_nonneg t))]

theorem response_pos (ht : Weak t) (a : 0 ≤ f) (i : Site n) : 0 ≤ R t f i := by
  apply sum_nonneg
  intro j _
  apply mul_nonneg (a j)
  rw [← BulkCorrelations.pair ht]
  exact (BulkCorrelations.model n ht).first le_rfl i j

theorem variance (ht : Weak t) (a : Sample M f) : cross t f f ≤ M*(M+M) := by
  have h := BulkCorrelations.variance ht a
  unfold PolynomialComparison.form at h
  simp_rw [BulkCorrelations.pair,mul_comm (D t _ _) (f _)] at h
  exact h

theorem schwarz (ht : Weak t) (a : 0 ≤ f) (b : 0 ≤ g) (L : ℝ) :
    2*L*cross t f g ≤ L^2*cross t f f + cross t g g := by
  let P := BulkCorrelations.model n ht
  have u : Observable (law n 1) (X f) := (PolynomialComparison.insertion P a).poly.cone.obs
  have v : Observable (law n 1) (X g) := (PolynomialComparison.insertion P b).poly.cone.obs
  have s := (grid n 1).stable
  have q := HermiteResponse.mono s ht.1.le
    ((Observable.const _ (2*L)).mul (u.mul v))
    (((Observable.const _ (L^2)).mul (u.mul u)).add (v.mul v))
    (fun x => by linarith only [sq_nonneg (L * X f x - X g x)])
  rw [HermiteResponse.add s ht.1.le ((Observable.const _ (L^2)).mul (u.mul u)) (v.mul v),
    HermiteResponse.scale,HermiteResponse.scale] at q
  rw [← second ht.1.le,← second ht.1.le,← second ht.1.le]
  exact q

theorem low (ht : Weak t) (a : Sample M f) (b : Sample M g) (L : ℝ) :
    2*L*cross t (small t L f) g ≤ M + M*(M+M) := by
  have u (i : Site n) : R t (small t L f) i ≤ R t f i := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right
    · unfold small
      split
      · exact le_rfl
      · exact a.pos j
    rw [← BulkCorrelations.pair ht]
    exact (BulkCorrelations.model n ht).first le_rfl i j
  refine (schwarz ht (small_pos t L a.pos) b.pos L).trans
    (add_le_add (le_trans ?_ a.total) (variance ht b))
  rw [cross,avg,mul_sum]
  apply sum_le_sum
  intro i _
  have k := mul_le_mul_of_nonneg_left (u i) (sq_nonneg L)
  rw [mul_left_comm]
  unfold small at *
  split
  next h => exact mul_le_of_le_one_right (a.pos i) (k.trans h)
  rw [zero_mul]
  exact a.pos i

theorem high (ht : Weak t) (a : Sample M f) (b : Sample M g) (L : ℝ) :
    cross t f g ≤ cross t (small t L f) g + M*L^6 * tree t f g := by
  unfold cross avg tree
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have p := response_pos ht a.pos i
  have q := response_pos ht b.pos i
  have m := a.nn
  have z := wp i
  unfold small
  split
  · exact le_add_of_nonneg_right (by positivity)
  next h =>
    have k : 1 ≤ L^6*(R t f i)^3 := by
      rw [show L^6*(R t f i)^3 = (L^2*R t f i)^3 by ring]
      exact one_le_pow₀ (le_of_not_ge h)
    rw [zero_mul,zero_add]
    calc
      _ ≤ M*w n i * R t g i := mul_le_mul_of_nonneg_right (a.cell i) q
      _ ≤ M*w n i * R t g i * (L^6*(R t f i)^3) :=
        le_mul_of_one_le_right (by positivity) k
      _ = _ := by ring

theorem lower (ht : Weak t) (a : Sample M f) (b : Sample M g) {L : ℝ}
    (p : 0 < L) (h : M + M*(M+M) + 1 ≤ 2*L*cross t f g) :
    1 ≤ (2*L*(M*L^6)) * tree t f g := by
  have u := mul_le_mul_of_nonneg_left (high ht a b L) (show 0 ≤ 2*L by positivity)
  linarith only [h,u,low ht a b L]

end
end Theory.MixedTree
