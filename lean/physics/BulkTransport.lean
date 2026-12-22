import math.BulkTransport
import physics.BulkDistribution
import physics.TransferDecay

/-!
# Agreement of continuum observables under lattice transport

Uniformly small changes to the sampled densities give null vectors
for the ordinary state. The argument permits a bounded total variation
of the error, so tests need no fixed support or sign.
-/
namespace Theory.BulkTransport
open QuarticLattice MassiveGreen Finset Filter Topology BulkState BulkDistribution
open StableTilt QuarticGibbs BulkSymmetry
open SmearFourth (E Weak)
open PolynomialComparison (X)
open PositiveSmear (D)
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t)
include ht in
theorem second (f : Site n → ℝ) :
    E t (fun x => X f x ^ 2) = ∑ i, f i * ∑ j, f j * D t i j := by
  let g (i : Site n) (x : Space n) := ∑ j, f j * SecondGriffiths.pair i j x
  have a (i : Site n) : Observable (law n 1) (g i) :=
    Observable.sum (F := fun j x => f j * SecondGriffiths.pair i j x)
      fun j => (Observable.const _ _).mul (SecondGriffiths.obs 1 _ _)
  have b (i : Site n) : E t (g i) = ∑ j, f j * D t i j :=
    StableTilt.linear (grid n 1).stable ht.1.le f (SecondGriffiths.obs 1 i)
  have h : (fun x => X f x ^ 2) = fun x => ∑ i, f i * g i x := by
    funext x
    rw [sq,X,sum_mul]
    simp only [g,SecondGriffiths.pair,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have k : E t (fun x => ∑ i, f i * g i x) = ∑ i, f i * E t (g i) :=
    StableTilt.linear (grid n 1).stable ht.1.le f a
  rw [h,k]
  simp_rw [b]

variable {M δ : ℝ}
include ht in
theorem row {f : Site n → ℝ} (m : ∑ j, |f j| ≤ M)
    (p : 0 < δ) (h : ∀ j, |f j| ≤ δ^2 * spacing n^2) (i : Site n) :
    ∑ j, |f j| * D t i j ≤ δ^2 + δ*(M+324) := by
  have a (j : Site n) : |f j| * D t i j ≤ δ^2*spacing n^2*green 1 i j +
      δ * (|f j| + spacing n^2 * TorusDecay.u i j ^ 2) := by
    have r := UniformClustering.trial le_rfl ht.1.le ht.2.1
      (PositiveSmear.wp (n := n)) (fun _ => le_rfl)
    refine (mul_le_mul_of_nonneg_left (r.upper i j) (abs_nonneg (f j))).trans ?_
    rw [mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right (h j) (nonneg zero_lt_one i j))
    rcases le_total (TorusDecay.u i j) δ with w|w
    · rw [mul_comm |f j|]
      exact mul_le_mul w (le_add_of_nonneg_right (by positivity)) (abs_nonneg _) p.le
    have k : 0 ≤ TorusDecay.u i j := p.le.trans w
    refine (mul_le_mul_of_nonneg_right (h j) k).trans ?_
    rw [mul_add]
    apply le_add_of_nonneg_of_le (by positivity)
    have e := mul_le_mul_of_nonneg_left w (mul_nonneg
      (mul_nonneg p.le (sq_nonneg (spacing n))) k)
    linarith only [e]
  have q := sum_le_sum (s := univ) fun j _ => a j
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,mul_assoc] at q
  have c := MassiveGreen.mass zero_lt_one i
  rw [one_mul] at c
  rw [c,mul_one] at q
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add m (TorusDecay.volume i)) p.le))

theorem negligible (x : algebra ht) (f : ∀ n, Site n → ℝ)
    (e : ∀ n, x.val n = X (f n)) (m : ∀ n, ∑ j, |f n j| ≤ M)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in QuarticTori.sizes,
      ∀ j, |f n j| ≤ δ^2*spacing n^2) : state ht (x^2) = 0 := by
  apply le_antisymm _ (BulkState.positive ht _)
  have c : Tendsto (fun δ : ℝ => M*(δ^2+δ*(M+324))) (𝓝[>] 0) (𝓝 0) := by
    have a : Continuous (fun δ : ℝ => M*(δ^2+δ*(M+324))) := by fun_prop
    simpa using (a.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto c
  filter_upwards [self_mem_nhdsWithin] with δ p
  change 0 < δ at p
  apply le_of_tendsto (BulkState.tendsto ht _)
  filter_upwards [(h δ p).filter_mono (SchwingerLimit.refines _)] with n a
  have mn : 0 ≤ M := (sum_nonneg (s := univ) fun j _ => abs_nonneg _).trans (m n)
  change E t (fun z => x.val n z ^ 2) ≤ _
  rw [e,second ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (m n) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row ht (m n) p a i) (abs_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have d : 0 ≤ D t i j := by
    rw [← BulkCorrelations.pair ht]
    exact (BulkCorrelations.model n ht).first le_rfl i j
  simpa only [abs_mul,abs_of_nonneg d] using le_abs_self (f n i * (f n j * D t i j))

def Agree (x y : algebra ht) : Prop :=
  ∀ G : algebra ht, state ht (x*G) = state ht (y*G)

theorem replace {x y : algebra ht} (h : state ht ((x-y)^2) = 0) : Agree ht x y := by
  intro G
  have q := BulkDistribution.cs ht (x-y) G
  rw [h,zero_mul,sub_mul,map_sub] at q
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm q (sq_nonneg _)))

variable (g : Motion)
theorem field {f k : Test} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in QuarticTori.sizes,
    ∀ i : Site n, |f (point i)-k (point (g.p n i))| ≤ ε) :
    Agree ht (Motion.act ht g (Φ ht f)) (Φ ht k) := by
  let u (n : ℕ) (j : Site n) := coeff f ((g.p n).symm j) - coeff k j
  apply replace
  apply negligible ht _ u (M := 16*size f+16*size k)
  · intro n
    funext x
    change (smear ht f).val n (g.turn x) - (smear ht k).val n x = _
    rw [read,read]
    unfold u X
    simp only [sub_mul,sum_sub_distrib]
    rw [← Equiv.sum_comp (g.p n) (fun j => coeff f ((g.p n).symm j)*x j)]
    simp only [Equiv.symm_apply_apply]
    rfl
  · intro n
    refine (sum_le_sum fun j _ => abs_sub (coeff f ((g.p n).symm j)) (coeff k j)).trans ?_
    rw [sum_add_distrib,Equiv.sum_comp (g.p n).symm (fun i => |coeff f i|)]
    exact add_le_add (BulkDistribution.mass f n) (BulkDistribution.mass k n)
  intro δ d
  filter_upwards [h (δ^2) (by positivity)] with n p
  intro j
  have a := p ((g.p n).symm j)
  rw [Equiv.apply_symm_apply] at a
  unfold u
  rw [coeff,coeff,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right a (sq_nonneg _)

theorem transport {I : Type} (s : Finset I) (f k : I → Test)
    (h : ∀ i, Agree ht (Motion.act ht g (Φ ht (f i))) (Φ ht (k i))) :
    state ht (∏ i ∈ s, Φ ht (f i)) = state ht (∏ i ∈ s, Φ ht (k i)) := by
  classical
  have u (r : Finset I) : Agree ht (Motion.act ht g (∏ i ∈ r, Φ ht (f i)))
      (∏ i ∈ r, Φ ht (k i)) := by
    induction r using Finset.induction_on with
    | empty =>
      rw [prod_empty,prod_empty]
      exact fun _ => rfl
    | @insert i r hi ih =>
      intro G
      rw [prod_insert hi,prod_insert hi,Motion.mul,mul_assoc,h i,mul_left_comm,
        ih,mul_left_comm,mul_assoc]
  have a := u s 1
  rwa [mul_one,mul_one,Motion.state_eq] at a

open scoped Fin.CommRing

theorem shifted {v : ∀ n, Site n} {a : Plane}
    (p : Tendsto (fun n => point (v n)) QuarticTori.sizes (𝓝 a)) (f : Test) :
    Agree ht (Motion.act ht (move v) (Φ ht f)) (Φ ht (translate a f)) :=
  field ht (move v) (uniform p f)

/-- Simultaneous translation invariance of every continuum Schwinger
moment, with no restriction on the displacement or on supports. -/
theorem invariant {I : Type} (s : Finset I) (f : I → Test) (a : Plane) :
    state ht (∏ i ∈ s, Φ ht (translate a (f i))) = state ht (∏ i ∈ s, Φ ht (f i)) :=
  (transport ht (move (shift a)) s f (fun i => translate a (f i))
    (fun i => shifted ht (precise a) (f i))).symm

end
end Theory.BulkTransport
