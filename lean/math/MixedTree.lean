import math.BulkCorrelations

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
open SmearFourth (E)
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

def small (t L : ℝ) (f : Site n → ℝ) (i : Site n) :=
  if L^2*R t f i ≤ 1 then f i else 0

theorem small_pos (t L : ℝ) (a : 0 ≤ f) : 0 ≤ small t L f := by
  intro i
  unfold small
  split
  · exact a i
  · exact le_rfl

end
end Theory.MixedTree
