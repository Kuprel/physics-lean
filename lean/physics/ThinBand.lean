import math.ThinBand
import physics.ScalarTransfer

/-!
# A positive-time source that survives the reflected quotient

Average over a thin time strip of fixed physical width. Its free
variance is bounded below by the plateau energy test. Reflecting and
translating the strip changes the covariance by at most the square
root of a discrete gradient estimate times the variance.
-/
namespace Theory.ThinBand
open QuarticLattice MassiveGreen PlateauProbe Finset Matrix
open ForwardShift PositiveTime BulkState
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ}

open UniformClustering
open PositiveSmear (D w wp)
open BulkSymmetry StableTilt QuarticGibbs Filter
open SmearFourth (E Weak)
variable {t : ℝ} (ht : Weak t)
include ht in
theorem bulk (hn : 10000 ≤ n) : (1/10000:ℝ)^2/100 ≤ cross (n := n) (D t) := by
  have v (i j : Site n) : green 1 i j ≤ D t i j + t*rate := by
    have q := first (m := 1) le_rfl ht.1.le ht.2.1 (w := w n) wp (fun _ => le_rfl)
      (trial le_rfl ht.1.le ht.2.1 wp (fun _ => le_rfl)) i j
    have x : |D t i j - green 1 i j| ≤ t*rate :=
      (le_mul_of_one_le_left (abs_nonneg _) (TorusDecay.one i j)).trans q
    exact sub_le_iff_le_add'.mp ((neg_sub _ _).symm.le.trans ((neg_le_abs _).trans x))
  have a := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum
    (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (v (back i) j) (pos j))) (pos i))
  simp only [mul_add,sum_add_distrib,← sum_mul,mass] at a
  have c := free hn
  have b := mul_le_mul_of_nonneg_right ht.2.2.1 (sq_nonneg (size n))
  have d := pow_le_pow_left₀ (by norm_num) (lower n) 2
  unfold cross at c ⊢
  linarith only [a,b,c,d]

def shifted := Motion.act ht mirror (T ht (width+width) (field ht sample))

theorem readout (n : ℕ) :
    eval ht (shifted ht * field ht sample) n = cross (n := n) (D t) := by
  let g (i : Site n) (x : Space n) := ∑ j, f n j * SecondGriffiths.pair (back i) j x
  have a (i : Site n) : Observable (law n 1) (g i) :=
    Observable.sum (F := fun j x => f n j * SecondGriffiths.pair (back i) j x)
      fun j => (Observable.const _ _).mul (SecondGriffiths.obs 1 _ _)
  have b (i : Site n) : E t (g i) = ∑ j, f n j * D t (back i) j :=
    StableTilt.linear (grid n 1).stable ht.1.le (f n) (SecondGriffiths.obs 1 (back i))
  have h : (shifted ht * field ht sample).val n = fun x => ∑ i, f n i * g i x := by
    funext x
    change (∑ i, f n i * x (back i)) * (∑ j, f n j * x j) = _
    rw [sum_mul]
    simp only [g,SecondGriffiths.pair,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [eval,h]
  have k : E t (fun x => ∑ i, f n i * g i x) = ∑ i, f n i * E t (g i) :=
    StableTilt.linear (grid n 1).stable ht.1.le (f n) a
  rw [k]
  simp_rw [b]
  rfl

theorem surviving :
    (1/10000:ℝ)^2/100 ≤ pairing ht (atom ht word) (T ht (width+width) (atom ht word)) := by
  have z : atom ht word = field ht sample := by
    change center ht (field ht sample ^ 1) = _
    rw [pow_one,center,BulkState.centered,zero_smul,sub_zero]
  rw [z,pairing,mul_comm]
  change _ ≤ state ht (shifted ht * field ht sample)
  apply ge_of_tendsto (BulkState.tendsto ht _)
  filter_upwards [(eventually_ge_atTop 10000).filter_mono
    ((SchwingerLimit.refines _).trans QuarticTori.large)] with n hn
  rw [readout]
  exact bulk ht hn

open ScalarTransfer (Step words Model)
open scoped InnerProductSpace

def source : words ht := ⟨atom ht word,Future.atom word⟩

theorem overlap (A : Model ht) :
    (1/10000:ℝ)^2/100 ≤ ⟪A.j (source ht), A.U (step.add step) (A.j (source ht))⟫_ℝ := by
  rw [A.action,A.gram]
  exact surviving ht

theorem nonzero (A : Model ht) : A.U (step.add step) ≠ 0 ∧ Nontrivial A.H := by
  have a := overlap ht A
  constructor
  · intro h
    rw [h,_root_.zero_apply,inner_zero_right] at a
    norm_num at a
  · refine ⟨A.j (source ht),0,fun h => ?_⟩
    rw [h,inner_zero_left] at a
    norm_num at a

/-- A reflected correlation at a fixed positive time bounds the transfer
away from zero for every sufficiently weak positive interaction. -/
theorem transfer_exists :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      let A := ScalarTransfer.build ht
      Nontrivial A.H ∧ A.U (step.add step) ≠ 0 ∧
      IsSelfAdjoint (A.U (step.add step)) ∧
      (∀ x, 0 ≤ ⟪x,A.U (step.add step) x⟫_ℝ) ∧
      ‖A.U (step.add step)‖ ≤ Real.exp (-1/80000) ∧ Real.exp (-1/80000) < 1 := by
  obtain ⟨ε,p,q⟩ := SmearFourth.interval
  refine ⟨ε,p,fun t h => ?_⟩
  let ht := q t h
  let A := ScalarTransfer.build ht
  have k := nonzero ht A
  refine ⟨ht,k.2,k.1,A.adjoint _,A.positive step,?_,Real.exp_lt_one_iff.mpr (by norm_num)⟩
  exact (A.bound _).trans_eq (by norm_num [step,Step.add])

end
end Theory.ThinBand
