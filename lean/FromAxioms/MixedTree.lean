import FromAxioms.BulkCorrelations

/-!
# A mixed fourth cumulant from an overlap of two sources

Keep the one-against-three smearing in the first two skeleton bounds.
On the part of the first source where its response is small, positivity
of the covariance bounds its overlap with the other source. The remaining
overlap forces a positive tree contribution.
-/
namespace FromAxioms.MixedTree
open QuarticLattice QuarticGibbs StableTilt SecondGriffiths Finset
open PositiveSmear (w wp D)
open LatticeSkeleton (deficit four)
open SmearFourth (E Weak)
open PolynomialComparison (X)
open BulkCorrelations (Sample)
noncomputable section
variable {n : ℕ} {t M : ℝ} {f g : Site n → ℝ}

def avg (a u : Site n → ℝ) := ∑ i, a i * u i

theorem add (a u v : Site n → ℝ) :
    avg a (fun i => u i + v i) = avg a u + avg a v := by simp only [avg,mul_add,sum_add_distrib]

theorem sub (a u v : Site n → ℝ) :
    avg a (fun i => u i - v i) = avg a u - avg a v := by simp only [avg,mul_sub,sum_sub_distrib]

theorem left (a : Site n → ℝ) (b : ℝ) (u : Site n → ℝ) :
    avg a (fun i => b * u i) = b * avg a u := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem right (a u : Site n → ℝ) (b : ℝ) :
    avg a (fun i => u i * b) = avg a u * b := by simp only [avg,sum_mul,mul_assoc]

theorem sum {I : Type} [Fintype I] (a : Site n → ℝ) (u : Site n → I → ℝ) :
    avg a (fun i => ∑ j, u i j) = ∑ j, avg a (fun i => u i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem mono (ha : 0 ≤ f) {u v : Site n → ℝ} (h : ∀ i, u i ≤ v i) : avg f u ≤ avg f v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ha i)

def R (t : ℝ) (f : Site n → ℝ) (i : Site n) := avg f (D t i)
def cross (t : ℝ) (f g : Site n → ℝ) := avg f (R t g)
def tree (t : ℝ) (f g : Site n → ℝ) := ∑ z, w n z * (R t f z)^3 * R t g z

def smear (f g : Site n → ℝ) (u : Site n → Site n → Site n → Site n → ℝ) :=
  avg g (fun i => avg f (fun j => avg f (fun k => avg f (u i j k))))

theorem averaged (t : ℝ) (f g : Site n → ℝ) :
    smear f g (fun i j k l => 24*t * ∑ z, w n z * D t i z * D t z j * D t z k * D t z l) =
      24*t * tree t f g := by
  unfold smear tree
  simp only [left,sum,right]
  apply congrArg (24*t * ·)
  apply sum_congr rfl
  intro z _
  have h : avg g (fun i => D t i z) = R t g z := by
    simp_rw [PositiveSmear.symm t _ z]
    rfl
  rw [h]
  change _ * R t f z * R t f z * R t f z = _
  ring

theorem swap (ht : 0 ≤ t) (a : Site n → ℝ) (F : Site n → Space n → ℝ)
    (h : ∀ i, Observable (law n 1) (F i)) :
    E t (fun x => avg a (fun i => F i x)) = avg a (fun i => E t (F i)) :=
  StableTilt.linear (grid n 1).stable ht a h

theorem obs_avg {F : Site n → Space n → ℝ} (a : Site n → ℝ)
    (h : ∀ i, Observable (law n 1) (F i)) :
    Observable (law n 1) (fun x => avg a (fun i => F i x)) :=
  Observable.sum (F := fun i x => a i * F i x) fun i => (Observable.const _ _).mul (h i)

theorem second (ht : 0 ≤ t) (f g : Site n → ℝ) :
    E t (fun x => X f x * X g x) = cross t f g := by
  have e (x : Space n) : X f x * X g x = avg f (fun i => avg g (fun j => pair i j x)) := by
    simp only [pair,left,right]
    rfl
  simp_rw [e]
  have h (i : Site n) := swap ht g (fun j => pair i j) (obs 1 i)
  rw [swap ht f (fun i x => avg g (fun j => pair i j x)) (fun i => obs_avg g (obs 1 i))]
  simp_rw [h]
  rfl

theorem symm (ht : 0 ≤ t) (f g : Site n → ℝ) : cross t f g = cross t g f := by
  rw [← second ht,← second ht]
  simp_rw [mul_comm (X f _) (X g _)]

theorem fourth (ht : 0 ≤ t) (f g : Site n → ℝ) :
    E t (fun x => X g x * X f x ^ 3) = smear f g (four 1 t (w n) wp) := by
  let F (i j k l : Site n) (x : Space n) := pair i j x * pair k l x
  let G (i j k : Site n) (x : Space n) := avg f (fun l => F i j k l x)
  let H (i j : Site n) (x : Space n) := avg f (fun k => G i j k x)
  let J (i : Site n) (x : Space n) := avg f (fun j => H i j x)
  have a (i j k l) : Observable (law n 1) (F i j k l) := (obs _ i j).mul (obs _ k l)
  have b (i j k) : Observable (law n 1) (G i j k) := obs_avg f (a i j k)
  have c (i j) : Observable (law n 1) (H i j) := obs_avg f (b i j)
  have d (i) : Observable (law n 1) (J i) := obs_avg f (c i)
  have e (x : Space n) : X g x * X f x ^ 3 = avg g (fun i => J i x) := by
    simp only [J,H,G,F,pair,left,right]
    change X g x * X f x ^ 3 = X g x * X f x * (X f x * X f x)
    ring
  have v (i j k) : E t (G i j k) = avg f (fun l => E t (F i j k l)) := swap ht f _ (a i j k)
  have h (i j) : E t (H i j) = avg f (fun k => E t (G i j k)) := swap ht f _ (b i j)
  have u (i) : E t (J i) = avg f (fun j => E t (H i j)) := swap ht f _ (c i)
  simp_rw [e]
  rw [swap ht g _ d]
  simp_rw [u,h,v]
  rfl

def connected (t : ℝ) (f g : Site n → ℝ) :=
  E t (fun x => X g x * X f x ^ 3) - 3 * cross t g f * cross t f f

theorem contractions (ht : 0 ≤ t) (f g : Site n → ℝ) :
    smear f g (deficit 1 t (w n) wp) = -connected t f g := by
  rw [connected,fourth ht]
  have h : avg f (fun i => avg f (fun j => D t j i)) = cross t f f := by
    have u (i j : Site n) : D t j i = D t i j := PositiveSmear.symm t j i
    unfold avg
    apply sum_congr rfl
    intro i _
    simp_rw [u i]
    rfl
  have p : avg f (fun i => avg f (fun j => D t i j)) = cross t f f := rfl
  have q : avg g (fun i => avg f (fun j => D t i j)) = cross t g f := rfl
  change smear f g (fun i j k l => D t i j * D t k l + D t i k * D t l j +
    D t i l * D t j k - four 1 t (w n) wp i j k l) = _
  simp only [smear,sub,add,left,right,h,p,q]
  ring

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

def small (t L : ℝ) (f : Site n → ℝ) (i : Site n) :=
  if L^2*R t f i ≤ 1 then f i else 0

theorem small_pos (t L : ℝ) (a : 0 ≤ f) : 0 ≤ small t L f := by
  intro i
  unfold small
  split
  · exact a i
  · exact le_rfl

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
end FromAxioms.MixedTree
