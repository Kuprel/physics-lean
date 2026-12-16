import FromAxioms.UniformClustering
import FromAxioms.SkeletonRemainder

/-!
# The two-vertex error is uniformly quadratic

There is no infrared volume factor and no power of the diagonal Green
function left in the error. The estimate also applies to repeated sites.
-/
namespace FromAxioms.UniformFourth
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

theorem loop (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (ha : ∀ z, a z = 4*t*w z)
    (h : Trial m (fun i j => S.D i j 0)) (hr : 0 ≤ r) (i j k : Site n) :
    bubble S i j k r ≤ 4*t*(48*B) := by
  have u (b : Site n) : ∑ z, w z*S.D b z r ^ 4 ≤ 16*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (TreeConvolution.mass hm hu b)
      (by norm_num : (0:ℝ) ≤ 16))
    rw [mul_sum]
    exact sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (control S hm h hr b z).2
      (hw z)).trans_eq (mul_left_comm _ _ _)
  have q : ∑ z, w z*S.D i z r^4 + ∑ z, w z*S.D j z r^4 + ∑ z, w z*S.D k z r^4 ≤ 48*B :=
    by linarith only [u i,u j,u k]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 4*t))
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro z _
  rw [link,ha,S.symm z j,S.symm z k]
  have p := mul_le_mul_of_nonneg_left (four_product (S.D i z r) (S.D j z r) (S.D k z r))
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ht) (hw z))
  linarith only [p]

def price (t : ℝ) := 18*(4*t)*(4*t*(48*B))

theorem price_nn (ht : 0 ≤ t) : 0 ≤ price t := by unfold price; have := bpos; positivity

def charge (t : ℝ) (w : Site n → ℝ) (j k l i : Site n) :=
  price t * w i * (S.D i j 0 + S.D i k 0 + S.D i l 0)

theorem source (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (ha : ∀ z, a z = 4*t*w z)
    (h : Trial m (fun i j => S.D i j 0)) (hr : 0 ≤ r) (i j k l : Site n) :
    18*a i*terms S i j k l r ≤ S.Z r*charge S t w j k l i := by
  have b (x y z) : S.Q i x r*bubble S i y z r ≤ S.Z r*S.D i x 0*(4*t*(48*B)) := by
    refine (mul_le_mul_of_nonneg_left (loop S hm ht hw hu ha h hr i y z) (S.positive hr i x)).trans ?_
    rw [S.norm r hr]
    have := bpos
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decrease S hr i x)
      (S.pos _ hr).le) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (b j k l) (b k l j)) (b l j k))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 18) (S.coeff i))).trans_eq ?_
  rw [ha,charge,price]
  ring

def constant := price 1 * (96*B)

theorem cost (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (h : Trial m (fun i j => S.D i j 0))
    (i j k l : Site n) :
    potential S (charge S t w j k l) i 0 ≤ S.Z 0 * (constant*t^2) := by
  have u (b : Site n) : ∑ z, w z*S.D b z 0 ^ 2 ≤ 16*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (TreeConvolution.mass hm hu b)
      (by norm_num : (0:ℝ) ≤ 16))
    rw [mul_sum]
    exact sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (control S hm h le_rfl b z).1
      (hw z)).trans_eq (mul_left_comm _ _ _)
  have p (b : Site n) : ∑ z, w z*S.D i z 0*S.D z b 0 ≤ 32*B := by
    refine le_trans ?_ ((add_le_add (u i) (u b)).trans_eq (by ring))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [S.symm z b,mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw z)
    linarith only [sq_nonneg (S.D i z 0 - S.D b z 0),sq_nonneg (S.D i z 0),sq_nonneg (S.D b z 0)]
  have q := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (p j) (p k)) (p l))
    (mul_nonneg (S.pos _ le_rfl).le (price_nn ht))
  refine le_trans (le_of_eq ?_) (q.trans_eq ?_)
  · rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [charge,S.norm _ le_rfl]
    ring
  unfold constant price
  ring

open LatticeGriffiths (two)
open LatticeSkeleton (deficit)

/-- The O(t²) bound is simultaneous for arbitrary nonnegative site
weights bounded by cell area, and arbitrary choices of the four sites. -/
theorem estimate (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ UniformClustering.radius)
    (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2) (i j k l : Site n) :
    let D := two m t w hw
    24*t*(∑ z, w z * D i z * D z j * D z k * D z l) - deficit m t w hw i j k l ≤
      constant*t^2 := by
  let P : QuadraticTilt.Model n := ⟨m,t,w,zero_lt_one.trans_le hm,ht,hw⟩
  let R := LatticeSkeleton.system P
  have e (x y : Site n) : R.D x y 0 = two m t w hw x y := LatticeSkeleton.original P
    (SecondGriffiths.pair x y)
  have h : Trial m (fun i j => R.D i j 0) := by
    simp_rw [e]
    exact UniformClustering.trial hm ht hs hw hu
  have v : 0 ≤ charge R t w j k l := fun z =>
    mul_nonneg (mul_nonneg (price_nn ht) (hw z))
      (add_nonneg (add_nonneg (R.first 0 le_rfl z j) (R.first 0 le_rfl z k))
        (R.first 0 le_rfl z l))
  have q := lower R j k l v (fun z r hr =>
    source R hm ht hw hu (fun _ => rfl) h hr z j k l) i le_rfl
  have b := q.trans (cost R hm ht hw hu h i j k l)
  have t0 : TreeMajorant.tree R j k l i 0 =
      R.Z 0 * (24*t*∑ z, w z * two m t w hw i z * two m t w hw z j *
        two m t w hw z k * two m t w hw z l) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [R.norm _ le_rfl,TreeMajorant.vertex]
    simp only [e]
    change R.Z 0 * _ * (6 * (4 * t * w z) * _ * _ * _) = _
    ring
  have t1 : R.K j k l i 0 = R.Z 0 * deficit m t w hw i j k l :=
    LatticeSkeleton.identity P i j k l
  rw [t0,t1,← mul_sub] at b
  exact le_of_mul_le_mul_left b (R.pos _ le_rfl)

end
end FromAxioms.UniformFourth
