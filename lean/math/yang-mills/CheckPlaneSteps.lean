import CheckSeam

/-!
# A time difference supported near the opposite plane

For a plane observable the reflected norm of a two-step change
is at most a constant times the ordinary norm divided by the
number of steps to the middle. No sign on a single link transfer
is required.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Wilson Reflected.EuclideanData WilsonPairing WilsonResampling
open scoped Classical ComplexConjugate
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace Mirror
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

open WilsonHankel Rectangle

omit [ν.IsHaarMeasure] in
theorem periodic_prob (l : ℕ+) : IsProbabilityMeasure (wilsonLaw g l β ν) := by
  rw [law_eq]
  exact tilt_prob _ _ (density_pos _)

attribute [local instance] periodic_prob

def planeCross (a b : C(Configuration g l,ℂ)) (t : ℕ) :=
  (∫ U, star (a U) * b (advance g l t U) ∂wilsonLaw g l β ν).re

theorem rp_later (h : l.val = 4*L) {a : C(Configuration g l,ℂ)} (u : InSlab 0 a)
    (b : C(Configuration g l,ℂ)) (s t : ℕ) :
    rp ν β (later s a) (later t b) = planeCross ν β a b (s+t) := by
  let f (U : Configuration g l) :=
    star (a (advance g l s (reversal g l U))) * b (advance g l t U)
  have c : Continuous f := by unfold f; fun_prop
  change (∫ U, f U ∂wilsonLaw g l β ν).re = _
  rw [← wilson_integral_advance ν β s c]
  unfold planeCross
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  change star (a (advance g l s (timeMirrorLinks (advance g l s U)))) *
    b (advance g l t (advance g l s U)) = _
  rw [advance_mirror,u.plane h,advance_add,Nat.add_comm t]

theorem cross_back (h : l.val = 4*L) {a b : C(Configuration g l,ℂ)}
    (u : InSlab 0 a) (w : InSlab 0 b) {s t : ℕ} (e : s+t = 4*L) :
    planeCross ν β a b s = planeCross ν β a b t := by
  let f (U : Configuration g l) := star (a U) * b (advance g l s U)
  have c : Continuous f := by unfold f; fun_prop
  have m := reversal_law ν l β
  have i := integral_map (μ := wilsonLaw g l β ν)
    m.measurable.aemeasurable c.aestronglyMeasurable
  rw [m.map_eq] at i
  change (∫ U, f U ∂wilsonLaw g l β ν).re = _
  rw [i]
  unfold planeCross
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  change star (a (timeMirrorLinks U)) * b (advance g l s (timeMirrorLinks U)) = _
  rw [u.plane h,advance_complement h e,w.plane h]

def planeStep (s d : ℕ) (a : C(Configuration g l,ℂ)) := later (s+2*d) a - later s a

theorem step_inside (h : l.val = 4*L) {s d : ℕ} (e : s+2*d ≤ 2*L)
    {a : C(Configuration g l,ℂ)} (v : InSlab 0 a) :
    InSlab (2*L) (planeStep s d a) := by
  have t := quarter_pos h
  exact (later_in (by omega) (by omega) v).sub (later_in (by omega) (by omega) v)

theorem cross_step (h : l.val = 4*L) {d : ℕ} (e : d ≤ L)
    {a b : C(Configuration g l,ℂ)} (v : InSlab 0 a) (w : InSlab 0 b) :
    rp ν β (planeStep (L-d) d a) (planeStep (L-d) d b) =
      2 * (planeCross ν β a b (2*L+2*d) - planeCross ν β a b (2*L)) := by
  unfold planeStep rp
  rw [sub_left,sub_right,sub_right]
  rw [show reflect (wilsonLaw g l β ν) (reversal g l) = rp ν β from rfl]
  simp only [rp_later ν β h v]
  rw [show L-d+2*d+(L-d+2*d) = 2*L+2*d by omega,
    show L-d+2*d+(L-d) = 2*L by omega,show L-d+(L-d+2*d) = 2*L by omega,
    cross_back ν β h v w (s := L-d+(L-d)) (t := 2*L+2*d) (by omega)]
  ring

theorem plane_max (h : l.val = 4*L) {a : C(Configuration g l,ℂ)}
    (v : InSlab 0 a) {s : ℕ} (p : s ≤ 2*L) :
    rp ν β (later s a) (later s a) ≤ rp ν β a a := by
  let x := fun i : ℕ => later i a
  have t (i j : ℕ) : rp ν β (x (i+1)) (x j) = rp ν β (x i) (x (j+1)) := by
    simp only [x,rp_later ν β h v,show i+1+j = i+(j+1) by omega]
  have w (i : ℕ) (u : i ≤ 2*L) : InSlab (2*L) (x i) := by
    have := quarter_pos h
    exact later_in (by omega) (by omega) v
  have q : DiscreteConvex (diagonalAt (rp ν β) x) (2*L) := by
    apply diagonal_convex t
    intro i hi
    unfold rp
    rw [test_eq,zero_smul,sub_zero]
    exact rp_nonneg ν β h ((w _ hi).sub (w i (by omega)))
  have r : diagonalAt (rp ν β) x 0 ≤ rp ν β a a := by simp [diagonalAt,x,later_zero]
  have e : diagonalAt (rp ν β) x (2*L) ≤ rp ν β a a := by
    apply le_trans _ r
    simp only [diagonalAt,x,rp_later ν β h v]
    exact le_of_eq (cross_back ν β h v v (by omega))
  exact q.bound r e p

theorem step_bound (h : l.val = 4*L) {s d n : ℕ}
    (p : d*n ≤ s) (q : s+d*(n+2) ≤ 2*L)
    {a : C(Configuration g l,ℂ)} (v : InSlab 0 a) :
    (n+1:ℝ)^2 * rp ν β (planeStep s d a) (planeStep s d a) ≤ 2 * rp ν β a a := by
  let r := s - d*n
  let x := fun i : ℕ => later (r+d*i) a
  have t (i j : ℕ) : rp ν β (x (i+1)) (x j) = rp ν β (x i) (x (j+1)) := by
    simp only [x,rp_later ν β h v]
    congr 1
    ring
  have m (i : ℕ) (u : i ≤ 2*n+2) : r+d*i ≤ 2*L := by
    have b := Nat.mul_le_mul_left d u
    rw [show d*(2*n+2) = d*n+d*(n+2) by ring] at b
    unfold r
    omega
  have w (i : ℕ) (u : i ≤ 2*n+2) : InSlab (2*L) (x i) := by
    have := quarter_pos h
    exact later_in (by omega) (by simpa using m i u) v
  have b : DiscreteConvex (secondDiff (diagonalAt (rp ν β) x)) (2*n) := by
    apply second_convex t
    intro i hi
    unfold rp
    rw [test_eq,one_smul]
    exact rp_nonneg ν β h (((w _ (by omega)).sub (w _ (by omega))).sub
      ((w _ (by omega)).sub (w _ (by omega))))
  have e := central_second b
  rw [← transfer_cross t n n n (by omega)] at e
  have j : cross (rp ν β) (x (n+2)) (x n) (x (n+2)) (x n) =
      rp ν β (planeStep s d a) (planeStep s d a) := by
    have a₁ : r+d*n = s := Nat.sub_add_cancel p
    have a₂ : r+d*(n+2) = s+2*d := by rw [Nat.mul_add,← add_assoc,a₁,Nat.mul_comm d 2]
    unfold planeStep
    simp only [cross,x,a₁,a₂,rp,sub_left,sub_right]
    ring
  rw [j] at e
  have u (i) (hi : i ≤ 2*n+2) : diagonalAt (rp ν β) x i ≤ rp ν β a a :=
    plane_max ν β h v (m i hi)
  have z : 0 ≤ diagonalAt (rp ν β) x (n+1) := rp_nonneg ν β h (w _ (by omega))
  linarith only [e,z,u _ le_rfl,u 0 (by omega)]

variable {ι : Type} [Fintype ι]
omit [ν.IsHaarMeasure] in
theorem rp_budget {a : ι → C(Configuration g l,ℂ)} {A : ℝ}
    (p : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) :
    ∑ i, rp ν β (a i) (a i) ≤ A := by
  unfold rp reflect
  rw [← Complex.re_sum,← integral_finsetSum _ (fun i _ =>
    prod_int (wilsonLaw g l β ν) (reversal g l) (a i) (a i))]
  apply (Complex.re_le_norm _).trans
  have b (U : Configuration g l) :
      ‖∑ i, star (a i (reversal g l U)) * a i U‖ ≤ A := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,norm_star]
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖a i (reversal g l U)‖) (fun i => ‖a i U‖)
    have t := mul_le_mul (p (reversal g l U)) (p U) (by positivity) (le_trans (by positivity) (p U))
    exact le_of_sq_le_sq (by rw [sq A]; exact c.trans t) (le_trans (by positivity) (p U))
  simpa using norm_integral_le_of_norm_le_const (ae_of_all (wilsonLaw g l β ν) b)

theorem step_sum (h : l.val = 4*L) {s d n : ℕ}
    (p : d*n ≤ s) (q : s+d*(n+2) ≤ 2*L)
    {a : ι → C(Configuration g l,ℂ)} (v : ∀ i, InSlab 0 (a i)) {A : ℝ}
    (r : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) :
    (n+1:ℝ)^2 * ∑ i, rp ν β (planeStep s d (a i)) (planeStep s d (a i)) ≤ 2*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rp_budget ν β r) zero_le_two)
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => step_bound ν β h p q (v i)

theorem rp_cauchy_sum (h : l.val = 4*L) {a b : ι → C(Configuration g l,ℂ)}
    (u : ∀ i, InSlab (2*L) (a i)) (v : ∀ i, InSlab (2*L) (b i)) :
    (∑ i, rp ν β (a i) (b i))^2 ≤
      (∑ i, rp ν β (a i) (a i)) * ∑ i, rp ν β (b i) (b i) := by
  have d (r : ℝ) : 0 ≤ (∑ i, rp ν β (b i) (b i)) * (r*r) +
      (-2*(∑ i, rp ν β (a i) (b i))) * r + ∑ i, rp ν β (a i) (a i) := by
    rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have t : InSlab (2*L) (a i - r • b i) := by
      intro U V e
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,u i U V e,v i U V e]
    have k := rp_nonneg ν β h t
    unfold rp at *
    rw [sub_left,sub_right,scale_left,sub_right,scale_right,scale_right,
      reflect_swap ν l β (b i) (a i)] at k
    linarith only [k]
  have z := discrim_le_zero d
  unfold discrim at z
  linarith only [z]

/-- Moving a product across the diametrically opposite plane has
second-order cost. The number of terms in the sum is arbitrary. -/
theorem opposite_slide (h : l.val = 4*L) {d n : ℕ} (p : d*(n+1) ≤ L)
    {a b : ι → C(Configuration g l,ℂ)} (u : ∀ i, InSlab 0 (a i))
    (v : ∀ i, InSlab 0 (b i)) {A B : ℝ}
    (r : ∀ U, ∑ i, ‖a i U‖^2 ≤ A^2) (t : ∀ U, ∑ i, ‖b i U‖^2 ≤ B^2) :
    (n+1:ℝ)^2 * |∑ i, (planeCross ν β (a i) (b i) (2*L+2*d) -
      planeCross ν β (a i) (b i) (2*L))| ≤ |A*B| := by
  rw [Nat.mul_add,Nat.mul_one] at p
  have e : d*n ≤ L-d := by omega
  have z : L-d+d*(n+2) ≤ 2*L := by rw [Nat.mul_add]; omega
  have y : L-d+2*d ≤ 2*L := by omega
  have c := rp_cauchy_sum ν β h (fun i => step_inside h y (u i))
    (fun i => step_inside h y (v i))
  have k := mul_le_mul (step_sum ν β h e z u r) (step_sum ν β h e z v t)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
      rp_nonneg ν β h (step_inside h y (v i)))) (by positivity)
  have x := (mul_le_mul_of_nonneg_left c (sq_nonneg ((n+1:ℝ)^2)))
  simp only [cross_step ν β h (show d ≤ L by omega) (u _) (v _),← Finset.mul_sum] at x
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,sq_abs,sq_abs]
  linarith only [x,k]

end Mirror

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.step_bound
#print axioms WilsonPublicCheck.Mirror.opposite_slide
