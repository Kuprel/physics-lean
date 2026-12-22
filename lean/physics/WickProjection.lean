import math.WickProjection
import physics.BulkCorrelations
import physics.QuarticPressure

/-!
# Approximating a local interaction by actual averages of the field

The mixed fourth contraction is subtracted twice. The contraction of
two averaged variables contributes at most one copy back. This retains
the heavy-mass error estimate with the original rather than an enlarged
probability space.
-/
namespace Theory.WickProjection
open Real MeasureTheory ProbabilityTheory Finset
open GaussianVertex StableTilt QuarticGibbs
noncomputable section

open QuarticLattice MassiveGreen GreenScales WickTail
open ResolventAverage (probe)
variable {n : ℕ} {m M L : ℝ} {w : Site n → ℝ}

theorem variance (hm : 1 ≤ m) (hw : Local w L) (k : ℕ) :
    (∫ x, (∑ i, w i * diff m (2^k*m) i x)^2 ∂law n m) ≤ rate L / 2^k := by
  let M := 2^k*m
  have hp := zero_lt_one.trans_le hm
  have le : m ≤ M := mass_le hm k
  have a := positive_difference n hp le
  have b := (QuarticLattice.positive n (hp.trans_le le)).inv.posSemidef
  have u := WickTail.variance hm hw k
  dsimp only at u
  rw [WickCoupling.gap_variance a b] at u
  rw [square (observable _ _)]
  refine le_trans ?_ u
  apply sum_le_sum
  intro i _
  rw [mul_comm 24,mul_assoc,Finset.mul_sum (a := (24:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (hw.nonneg i)
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (24:ℝ)]
  exact mul_le_mul_of_nonneg_left (entry hp le i j) (hw.nonneg j)

end
end Theory.WickProjection

/-!
# Exponential decay uniform in the averaging mass

Averaging the source end of the two-point equation replaces one free
propagator by the difference of the light and heavy propagators.
The same weighted estimates therefore apply at every averaging scale.
-/
namespace Theory.AverageDecay
open Real Finset QuarticLattice MassiveGreen TorusDecay TreeConvolution
open LatticeGriffiths (two)
open UniformClustering
open ResolventAverage (weights)
noncomputable section

variable {n : ℕ} {m t M : ℝ} {w : Site n → ℝ}

theorem major (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, w z ≤ spacing n^2) (h : Trial m (two m t w hw))
    (i j : Site n) (K : Site n → ℝ) (k : ∀ z, 0 ≤ K z ∧ K z ≤ green m i z) :
    W i j * |-(4*t) * ∑ z, w z * (K z * remainder m t w hw z j)| ≤
      4*t*(3*1*(3*B)+24*t*(73*B)*B) := by
  have hp := zero_lt_one.trans_le hm
  let D := two m t w hw
  let R := remainder m t w hw
  let A : ℝ := 1
  have b := diag h
  let L := 24*t*(73*B)
  have p (z) : W z j * |R z j| ≤ 3*A*(W z j*D z j) + L := by
    unfold R
    rw [split]
    have v := tree hm ht hw hu h z j
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (show 0 ≤ W z j from (exp_pos _).le)).trans ?_
    rw [mul_add,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
      abs_of_nonneg (LatticeGriffiths.positive hp ht hw z j)]
    apply add_le_add _ v
    rw [← mul_assoc, mul_comm (W _ _) (3*_ ), mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b z) (by norm_num))
      (mul_nonneg (exp_pos _).le (LatticeGriffiths.positive hp ht hw z j))
  have l := TreeConvolution.linear hm hw hu h i j
  have q := TreeConvolution.row hm hw hu i
  have r : 0 ≤ L := by have := bpos; unfold L; positivity
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4*t),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (show 0 ≤ W i j from
    (exp_pos _).le)).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left l (show 0 ≤ 3*A by positivity))
    (mul_le_mul_of_nonneg_left q r))
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have c := nonneg hp i z
  have r₀ : 0 ≤ K z := (k z).1
  rw [abs_mul,abs_of_nonneg (hw z),abs_mul,abs_of_nonneg r₀]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (k z).2 (abs_nonneg (R z j))) (hw z))
    (show 0 ≤ W i j from (exp_pos _).le)).trans ?_
  refine (mul_le_mul_of_nonneg_right (triangle i z j)
    (mul_nonneg (hw z) (mul_nonneg c (abs_nonneg _)))).trans ?_
  have u := mul_le_mul_of_nonneg_left (p z)
    (mul_nonneg (hw z) (mul_nonneg (show 0 ≤ W i z from (exp_pos _).le) c))
  unfold D R at u
  linarith only [u]

theorem upper (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius)
    (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (le : m ≤ M) (i j : Site n) :
    ∑ k, weights m M i k * two m t w hw k j ≤ kernel m M i j + u i j := by
  have hp := zero_lt_one.trans_le hm
  have b := major hm ht hw hu (trial hm ht hs hw hu) i j (kernel m M i) (fun z =>
    ⟨sub_nonneg.mpr (GreenScales.anti hp le _ _),
      sub_le_self _ (nonneg (hp.trans_le le) _ _)⟩)
  rw [← identity hp ht hw le] at b
  have p := bpos
  have q := mul_le_mul_of_nonneg_right (small ht hs).1 (by positivity : 0 ≤ t*B^2)
  have r := (small ht hs).2
  unfold rate at r
  have a := le_of_mul_le_mul_left (b.trans (show _ ≤ W i j * u i j by
    rw [TorusDecay.mul]; linarith only [q,r])) (exp_pos _)
  linarith only [(le_abs_self _).trans a]

theorem decay (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : t ≤ radius)
    (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, w z ≤ spacing n^2)
    (le : m ≤ M) (i j : Site n) (p : 1 ≤ TorusDecay.dist i j) :
    ∑ k, weights m M i k * two m t w hw k j ≤ 110657 * exp (-TorusDecay.dist i j / 16) := by
  have a := ScaledGreen.exponential hm (lip i) i j (TorusDecay.self i) p
  have b : exp (-TorusDecay.dist i j/8) ≤ exp (-TorusDecay.dist i j/16) :=
    exp_le_exp.mpr (by linarith only [p])
  refine (upper hm ht hs hw hu le i j).trans ?_
  unfold kernel u
  linarith only [a,b,nonneg ((zero_lt_one.trans_le hm).trans_le le) i j]

end
end Theory.AverageDecay

/-!
# Transferring the averaging error through the interaction

Squaring the Gibbs density doubles the coupling. A ratio of partition
functions costs at most an exponential in the physical area, uniformly
in the mesh. The observable is estimated at doubled coupling, while
the error itself is estimated in the free Gaussian law.
-/
namespace Theory.TiltedProjection
open Real MeasureTheory ProbabilityTheory Finset
open QuarticLattice StableTilt NelsonStability QuarticPressure WickTail
open UniformClustering (radius)
noncomputable section

variable {n : ℕ} {m t L R : ℝ} {w v : Site n → ℝ}

theorem priceBound (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (hw : Local w L) :
    Z m (2*t) w hw.nonneg ≤ exp (2*price*t*L) * Z m t w hw.nonneg ^ 2 := by
  have x : (∑ i, |t*w i|) ≤ t*L := by
    simp_rw [abs_of_nonneg (mul_nonneg ht (hw.nonneg _)),← mul_sum]
    exact mul_le_mul_of_nonneg_left hw.area ht
  have a := ratio hm (by positivity : 0 ≤ 2*t) hs ht hw.nonneg hw.cell hw.nonneg
  have b := ratio hm (le_refl (0:ℝ)) UniformClustering.radius_pos.le ht
    hw.nonneg hw.cell hw.nonneg
  simp only [zero,zero_mul,sub_zero] at b
  have d (i : Site n) : |t*w i - 2*t*w i| = |t*w i| := by
    rw [show t*w i - 2*t*w i = -(t*w i) by ring,abs_neg]
  simp_rw [d] at a
  have p : 0 ≤ Z m t w hw.nonneg := ((localGrid m w hw.nonneg).stable.partition ht).le
  have e := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left x price_pos.le)) p
  have q := a.trans e
  refine q.trans ((le_mul_of_one_le_right (mul_nonneg (exp_pos _).le p) (b.trans e)).trans_eq ?_)
  rw [mul_mul_mul_comm,← exp_add,← sq]
  congr 2
  ring

theorem estimate (hm : 1 ≤ m) (ht : 0 ≤ t) (hs : 2*t ≤ radius)
    (hw : Local w L) (hv : Local v R) (k : ℕ)
    {F : Space n → ℝ} (a : Observable (law n m) F) {D : ℝ}
    (p : mean (law n m) (localGrid m w hw.nonneg).action (fun x => F x ^ 2) (2*t) ≤ D) :
    |mean (law n m) (localGrid m w hw.nonneg).action
      (fun x => F x * discrepancy m k v x) t| ≤
      √(D * exp (2*price*t*L) * (rate R / 2^k)) :=
  transfer (localGrid m w hw.nonneg).stable ht a (observable m k v)
    (priceBound hm ht hs hw) p (WickProjection.variance hm hv k)

end
end Theory.TiltedProjection
