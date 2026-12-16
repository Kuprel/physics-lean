import FromAxioms.UniformFourth
import FromAxioms.SmoothProbe

/-!
# A fixed smooth source in the bulk

The source is a direct smearing of the field, with no inverse covariance
in the smearing. Its free variance has a strictly positive lower bound by
testing the Dirichlet form on a piecewise linear plateau. The interacting
variance then has a uniform lower bound at sufficiently small coupling.
-/
namespace FromAxioms.PositiveSmear
open QuarticLattice MassiveGreen PlateauProbe Finset Matrix UniformClustering
open LatticeGriffiths (two)
noncomputable section
variable {n : ℕ} {t : ℝ}

def f (n : ℕ) (i : Site n) := spacing n^2 * SmoothProbe.field n i
def w (n : ℕ) (_ : Site n) := spacing n^2
theorem hp (i : Site n) : 0 ≤ f n i :=
  mul_nonneg (sq_nonneg _) (mul_nonneg SmoothProbe.bump.nonneg SmoothProbe.bump.nonneg)
theorem le (i : Site n) : f n i ≤ w n i :=
  mul_le_of_le_one_right (sq_nonneg _) ((le_abs_self _).trans (SmoothProbe.bounded i))
theorem wp (i : Site n) : 0 ≤ w n i := sq_nonneg _

theorem total (n : ℕ) : ∑ i, f n i ≤ 9 := by
  apply le_trans _ (area n)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ region n
  · rw [mark,if_pos hi,mul_one]; exact le i
  have x := SmoothProbe.compare SmoothProbe.lipschitz.choose_spec i
  rw [outside i hi,abs_zero,mul_zero] at x
  rw [f,mark,if_neg hi,abs_nonpos_iff.mp x]

theorem pairing (n : ℕ) : 1 ≤ f n ⬝ᵥ shape n := by
  have a (i : Site n) : 0 ≤ shape n i := mul_nonneg (interval _).1 (interval _).1
  calc
    1 = ∑ _i : Block n, spacing n ^ 2 := by simp [Block,spacing]; field_simp
    _ ≤ ∑ i ∈ univ.map (square n), f n i * shape n i := by
      rw [sum_map]
      apply sum_le_sum
      intro i _
      rw [f,mul_assoc]
      exact le_mul_of_one_le_right (sq_nonneg _)
        (one_le_mul_of_one_le_of_one_le (SmoothProbe.plateau n i) (plateau n i))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hp i) (a i))

theorem energy (n : ℕ) : shape n ⬝ᵥ (precision n 1 *ᵥ shape n) ≤ 45 := by
  rw [precision,add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_eq_transpose_of_trivial,vecMul_transpose,
    gradient_eq,one_mul]
  exact (add_le_add (mass_bound n) (kinetic n)).trans (by norm_num)

def variance (D : Site n → Site n → ℝ) := ∑ i, f n i * ∑ j, f n j * D i j

theorem free (n : ℕ) : 1/45 ≤ variance (n := n) (green 1) := by
  let P := precision n 1
  let v := P⁻¹ *ᵥ f n
  have pos := QuarticLattice.positive n (show (0:ℝ)<1 by norm_num)
  have u : P *ᵥ v = f n := by
    rw [show v = P⁻¹ *ᵥ f n from rfl,mulVec_mulVec,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr pos.det_pos.ne'),one_mulVec]
  have k : v ⬝ᵥ P *ᵥ shape n = f n ⬝ᵥ shape n := by
    rw [Matrix.dotProduct_mulVec,← mulVec_transpose,← Matrix.conjTranspose_eq_transpose_of_trivial,
      show Pᴴ = P from pos.isHermitian,u]
  have z : v ⬝ᵥ f n = variance (n := n) (green 1) := by
    rw [dotProduct_comm]
    apply sum_congr rfl
    intro i _
    apply congrArg (f n i * ·)
    apply sum_congr rfl
    intro j _
    rw [GreenScales.symmetric (by norm_num : (0:ℝ)<1) j i,mul_comm]
    rfl
  have h : 0 ≤ ((45:ℝ) • v - shape n) ⬝ᵥ P *ᵥ ((45:ℝ) • v - shape n) := by
    simpa only [star_trivial] using pos.posSemidef.dotProduct_mulVec_nonneg ((45:ℝ) • v - shape n)
  rw [mulVec_sub,mulVec_smul,u,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,k,z,
    dotProduct_comm (shape n) (f n)] at h
  simp only [smul_eq_mul] at h
  change 0 ≤ _ - (_ - shape n ⬝ᵥ precision n 1 *ᵥ shape n) at h
  linarith only [h,pairing n,energy n]

def D (t : ℝ) (i j : Site n) := two 1 t (w n) wp i j
theorem symm (t : ℝ) (i j : Site n) : D t i j = D t j i :=
  TreeConvolution.exchange 1 t wp i j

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

def response (t : ℝ) (i : Site n) := ∑ j, f n j * D t i j

theorem jensen (x : Site n → ℝ) : (∑ i, f n i*x i)^2 ≤ 9 * ∑ i, f n i*(x i)^2 := by
  let b := ∑ i, f n i*x i
  have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (hp i) (sq_nonneg (9*x i - b))
  have e (i : Site n) : f n i*(9*x i-b)^2 =
      81*(f n i*x i^2)-18*b*(f n i*x i)+b^2*f n i := by ring
  simp_rw [e] at h
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  have j := mul_le_mul_of_nonneg_left (total n) (sq_nonneg b)
  unfold b at h j
  linarith only [h,j]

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
end FromAxioms.PositiveSmear

/-!
# A strictly negative smooth fourth cumulant throughout the joint limit

The same smooth compactly supported source and the same coupling work
for every ultraviolet cutoff, with the interaction on the entire torus.
-/
namespace FromAxioms.SmearFourth
open QuarticLattice QuarticGibbs StableTilt PositiveSmear SecondGriffiths
open LatticeSkeleton (deficit four)
open Finset
noncomputable section
variable {n : ℕ} {t : ℝ}

def avg (g : Site n → ℝ) := ∑ i, f n i * g i

theorem add (g h : Site n → ℝ) : avg (fun i => g i + h i) = avg g + avg h := by
  simp only [avg,mul_add,sum_add_distrib]

theorem sub (g h : Site n → ℝ) : avg (fun i => g i - h i) = avg g - avg h := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem left (a : ℝ) (g : Site n → ℝ) : avg (fun i => a * g i) = a * avg g := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem right (g : Site n → ℝ) (a : ℝ) : avg (fun i => g i * a) = avg g * a := by
  simp only [avg,sum_mul,mul_assoc]

theorem sum {I : Type} [Fintype I] (g : Site n → I → ℝ) :
    avg (fun i => ∑ j, g i j) = ∑ j, avg (fun i => g i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem mono {g h : Site n → ℝ} (e : ∀ i, g i ≤ h i) : avg g ≤ avg h :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (hp i)

def smear (g : Site n → Site n → Site n → Site n → ℝ) :=
  avg (fun i => avg (fun j => avg (fun k => avg (g i j k))))

theorem smeared_tree (n : ℕ) (t : ℝ) :
    smear (fun i j k l => 24*t * ∑ z, w n z * D t i z * D t z j * D t z k * D t z l) =
      24*t * ∑ z, w n z * response t z^4 := by
  unfold smear
  simp only [left,sum,right]
  apply congrArg (24*t * ·)
  apply sum_congr rfl
  intro z _
  have h : avg (fun i => D t i z) = response t z := by
    simp_rw [PositiveSmear.symm t _ z]
    rfl
  rw [h]
  change _ * response t z * response t z * response t z = _
  ring

def X (n : ℕ) : StrongDual ℝ (Space n) :=
  ∑ i, f n i • (grid n 1).field i

theorem expansion (x : Space n) : X n x = avg (fun i => x i) := by
  rw [X,_root_.sum_apply]
  rfl

def E (t : ℝ) (F : Space n → ℝ) := mean (law n 1) (grid n 1).action F t

theorem swap (ht : 0 ≤ t) (F : Site n → Space n → ℝ)
    (h : ∀ i, Observable (law n 1) (F i)) :
    E t (fun x => avg (fun i => F i x)) = avg (fun i => E t (F i)) :=
  StableTilt.linear (grid n 1).stable ht (f n) h

theorem obs_avg {F : Site n → Space n → ℝ}
    (h : ∀ i, Observable (law n 1) (F i)) :
    Observable (law n 1) (fun x => avg (fun i => F i x)) :=
  Observable.sum (F := fun i x => f n i * F i x) fun i => (Observable.const _ _).mul (h i)

theorem second (n : ℕ) (ht : 0 ≤ t) :
    (grid n 1).moment (X n) 2 t = variance (n := n) (D t) := by
  have e (x : Space n) : X n x ^ 2 = avg (fun i => avg (fun j => pair i j x)) := by
    simp only [sq,expansion,pair,left,right]
  rw [Grid.moment]
  simp_rw [e]
  have h (i : Site n) := swap ht (fun j => pair i j) (obs 1 i)
  change E t _ = _
  rw [swap ht (fun i x => avg (fun j => pair i j x)) (fun i => obs_avg (obs 1 i))]
  simp_rw [h]
  rfl

theorem fourth (n : ℕ) (ht : 0 ≤ t) :
    (grid n 1).moment (X n) 4 t = smear (four 1 t (w n) wp) := by
  let F (i j k l : Site n) (x : Space n) := pair i j x * pair k l x
  let G (i j k : Site n) (x : Space n) := avg (fun l => F i j k l x)
  let H (i j : Site n) (x : Space n) := avg (fun k => G i j k x)
  let J (i : Site n) (x : Space n) := avg (fun j => H i j x)
  have a (i j k l) : Observable (law n 1) (F i j k l) := (obs _ i j).mul (obs _ k l)
  have b (i j k) : Observable (law n 1) (G i j k) := obs_avg (a i j k)
  have c (i j) : Observable (law n 1) (H i j) := obs_avg (b i j)
  have d (i) : Observable (law n 1) (J i) := obs_avg (c i)
  have e (x : Space n) : X n x ^ 4 = avg (fun i => J i x) := by
    simp only [J,H,G,F,pair,expansion,left,right]
    ring
  have g (i j k) : E t (G i j k) = avg (fun l => E t (F i j k l)) :=
    swap ht _ (a i j k)
  have h (i j) : E t (H i j) = avg (fun k => E t (G i j k)) := swap ht _ (b i j)
  have u (i) : E t (J i) = avg (fun j => E t (H i j)) := swap ht _ (c i)
  rw [Grid.moment]
  simp_rw [e]
  change E t _ = _
  rw [swap ht _ d]
  simp_rw [u,h,g]
  rfl

theorem contractions (n : ℕ) (ht : 0 ≤ t) :
    smear (deficit 1 t (w n) wp) = -(grid n 1).connected (X n) t := by
  rw [Grid.connected,second n ht,fourth n ht]
  have h : avg (n := n) (fun i => avg (fun j => D t j i)) = variance (n := n) (D t) := by
    have u (i j : Site n) : D t j i = D t i j := PositiveSmear.symm t j i
    unfold avg
    apply sum_congr rfl
    intro i _
    simp_rw [u i]
  have p : avg (n := n) (fun i => avg (fun j => D t i j)) = variance (n := n) (D t) := rfl
  change smear (fun i j k l => D t i j * D t k l + D t i k * D t l j +
    D t i l * D t j k - four 1 t (w n) wp i j k l) = _
  simp only [smear,sub,add,left,right,h,p]
  ring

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
end FromAxioms.SmearFourth
