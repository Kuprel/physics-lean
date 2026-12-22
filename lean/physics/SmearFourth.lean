import math.SmearFourth
import physics.SmoothProbe
import physics.UniformFourth

/-!
# A fixed smooth source in the bulk

The source is a direct smearing of the field, with no inverse covariance
in the smearing. Its free variance has a strictly positive lower bound by
testing the Dirichlet form on a piecewise linear plateau. The interacting
variance then has a uniform lower bound at sufficiently small coupling.
-/
namespace Theory.PositiveSmear
open QuarticLattice MassiveGreen PlateauProbe Finset Matrix UniformClustering
open LatticeGriffiths (two)
noncomputable section
variable {n : ℕ} {t : ℝ}

theorem bulk (n : ℕ) (ht : 0 ≤ t) (hs : t ≤ radius) (hb : 7290*t*rate ≤ 1) :
    1/90 ≤ variance (n := n) (D t) := by
  have v (i j : Site n) : green 1 i j ≤ D t i j + t*rate := by
    have q := first (m := 1) le_rfl ht hs (w := w n) wp (fun _ => le_rfl)
      (trial le_rfl ht hs wp (fun _ => le_rfl)) i j
    have x : |D t i j - green 1 i j| ≤ t*rate :=
      (le_mul_of_one_le_left (abs_nonneg _) (TorusDecay.one i j)).trans q
    exact sub_le_iff_le_add'.mp ((neg_sub _ _).symm.le.trans
      ((neg_le_abs _).trans x))
  have a := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum
    (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (v i j) (hp j))) (hp i))
  simp only [mul_add,sum_add_distrib,← sum_mul] at a
  have b := mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (sum_nonneg (s := univ) (fun i _ => hp (n := n) i)) (total n))
      (mul_nonneg ht rate_pos.le)
  have c := free n
  unfold variance at c ⊢
  linarith only [c,a,b,hb]

def floor := (1/90:ℝ)^4/9^3

theorem floor_pos : 0 < floor := by unfold floor; positivity

theorem tree (n : ℕ) (ht : 0 ≤ t) (hs : t ≤ radius) (hb : 7290*t*rate ≤ 1) :
    floor ≤ ∑ i, w n i * response t i ^ 4 := by
  have u := bulk n ht hs hb
  have v := (pow_le_pow_left₀ (by norm_num) u 2).trans (jensen (response (n := n) t))
  have y := pow_le_pow_left₀ (by norm_num) v 2
  have z := jensen (fun i : Site n => response t i ^ 2)
  simp_rw [← pow_mul] at z
  refine le_trans ?_ (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le i) (by positivity : 0 ≤ response t i ^ 4))
  unfold floor
  linarith only [y,z]

end
end Theory.PositiveSmear

/-!
# A strictly negative smooth fourth cumulant throughout the joint limit

The same smooth compactly supported source and the same coupling work
for every ultraviolet cutoff, with the interaction on the entire torus.
-/
namespace Theory.SmearFourth
open QuarticLattice QuarticGibbs StableTilt PositiveSmear SecondGriffiths
open LatticeSkeleton (deficit four)
open Finset
noncomputable section
variable {n : ℕ} {t : ℝ}

def loss := (9:ℝ)^4 * UniformFourth.constant

theorem error (n : ℕ) (ht : 0 ≤ t) (hs : t ≤ UniformClustering.radius) :
    24*t*(∑ z, w n z * response t z^4) + (grid n 1).connected (X n) t ≤ loss*t^2 := by
  have q : smear (fun i j k l => 24*t * (∑ z, w n z * D t i z * D t z j * D t z k * D t z l) -
      deficit 1 t (w n) wp i j k l) ≤
      smear (n := n) (fun _ _ _ _ => UniformFourth.constant*t^2) :=
    mono fun i => mono fun j => mono fun k => mono fun l =>
      UniformFourth.estimate le_rfl ht hs wp (fun _ => le_rfl) i j k l
  have z := smeared_tree n t
  have u := contractions n ht
  unfold smear at q z u
  simp only [sub] at q
  rw [z,u,sub_neg_eq_add] at q
  refine q.trans ?_
  have b : 0 ≤ UniformFourth.constant := mul_nonneg (UniformFourth.price_nn zero_le_one)
    (mul_nonneg (by norm_num) TorusDecay.bpos.le)
  have r := pow_le_pow_left₀ (sum_nonneg (s := univ) (fun i _ => hp (n := n) i)) (total n) 4
  simp only [avg,← sum_mul]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right r (mul_nonneg b (sq_nonneg t))]

open UniformClustering

def Weak (t : ℝ) : Prop := 0 < t ∧ t ≤ radius ∧ 7290*t*rate ≤ 1 ∧
    loss*t ≤ 12*PositiveSmear.floor

theorem interval : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, Weak t := by
  have p := rate_pos
  have q := PositiveSmear.floor_pos
  have b : 0 ≤ loss := mul_nonneg (by norm_num) (mul_nonneg
    (UniformFourth.price_nn zero_le_one) (mul_nonneg (by norm_num) TorusDecay.bpos.le))
  let ε := min radius (min (1/(7290*rate)) (12*PositiveSmear.floor/(loss+1)))
  have k := radius_pos
  refine ⟨ε,by unfold ε; positivity,?_⟩
  rintro t ⟨ht,hs⟩
  rcases le_min_iff.mp hs with ⟨u,r⟩
  rcases le_min_iff.mp r with ⟨v,w⟩
  refine ⟨ht,u,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp v]
  · linarith only [(le_div_iff₀ (by positivity)).mp w,ht]

/-- A common strictly negative margin for the original, fully interacting
tori. The source is sampled from SmoothProbe.profile for n ≥ 2. -/
theorem strict (ht : Weak t) (n : ℕ) :
    (grid n 1).connected (X n) t ≤ -12*PositiveSmear.floor*t := by
  have p := mul_le_mul_of_nonneg_right ht.2.2.2 ht.1.le
  have b := mul_le_mul_of_nonneg_left (PositiveSmear.tree n ht.1.le ht.2.1 ht.2.2.1) ht.1.le
  linarith only [p,b,error n ht.1.le ht.2.1]

end
end Theory.SmearFourth
