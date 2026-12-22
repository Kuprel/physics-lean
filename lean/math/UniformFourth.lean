import math.UniformClustering
import math.SkeletonRemainder

/-!
# The two-vertex error is uniformly quadratic

There is no infrared volume factor and no power of the diagonal Green
function left in the error. The estimate also applies to repeated sites.
-/
namespace Theory.UniformFourth
open Real QuarticLattice MassiveGreen TorusDecay Finset TreeConvolution
open SkeletonBound SkeletonRemainder MassMonotonicity
noncomputable section
variable {n : ℕ} {m t : ℝ} {w a c r : Site n → ℝ}

theorem powers {C W u d : ℝ} (hc : 0 ≤ C) (hp : 1 ≤ W) (hq : 0 ≤ u) (hu : u ≤ 1)
    (hd : 0 ≤ d) (h : d ≤ C+u) :
    let T := (W^2*C)^2+C^10+u^2
    d^2 ≤ 16*T ∧ d^4 ≤ 16*T := by
  let T := (W^2*C)^2+C^10+u^2
  have b : C^2 ≤ (W^2*C)^2 :=
    pow_le_pow_left₀ hc (le_mul_of_one_le_left hc (one_le_pow₀ hp)) _
  have e : C^2 ≤ T := b.trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (sq_nonneg _)))
  have p := (sq_nonneg C).trans e
  rcases le_total C u with q|q
  · have a : d ≤ 2*u := by linarith only [h,q]
    have l : u^2 ≤ T := le_add_of_nonneg_left (by positivity)
    have j := pow_le_pow_of_le_one hq hu (show 2 ≤ 4 by norm_num)
    exact ⟨show _ ≤ 16*T by linarith only [pow_le_pow_left₀ hd a 2,l,p],
      show _ ≤ 16*T by linarith only [pow_le_pow_left₀ hd a 4,l,j]⟩
  have a : d ≤ 2*C := by linarith only [h,q]
  have k : C^4 ≤ T := by
    rcases le_total C 1 with l|l
    · exact (pow_le_pow_of_le_one hc l (by norm_num : 2 ≤ 4)).trans e
    exact (pow_le_pow_right₀ l (show 4 ≤ 10 by norm_num)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  exact ⟨show _ ≤ 16*T by linarith only [pow_le_pow_left₀ hd a 2,e,p],
    show _ ≤ 16*T by linarith only [pow_le_pow_left₀ hd a 4,k]⟩

variable (S : System m a c)

theorem control (hm : 1 ≤ m) (h : Trial m (fun i j => S.D i j 0))
    (hr : 0 ≤ r) (i j : Site n) :
    S.D i j r ^ 2 ≤ 16*envelope m i j ∧ S.D i j r ^ 4 ≤ 16*envelope m i j :=
  powers (nonneg (zero_lt_one.trans_le hm) i j) (one i j) (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith only [TorusDecay.positive i j] :
      -TorusDecay.dist i j / 16 ≤ 0)) (S.first r hr i j) ((decrease S hr i j).trans (h.upper i j))

theorem four_product (x y z : ℝ) : x^2*y*z ≤ x^4+y^4+z^4 := by
  linarith only [sq_nonneg (x^2-y*z),sq_nonneg (y^2-z^2),sq_nonneg (x^2),sq_nonneg (y^2),
    sq_nonneg (z^2)]

end
end Theory.UniformFourth
