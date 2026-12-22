import CheckPlaneSteps
import math.WilsonPrediction

/-!
# Moving the far wall of a finite prediction

A finite sum of products of two plane observables predicts an insertion in
the first quarter. Moving just the far plane changes the linear term in its
least-squares score at first order and the quadratic term at second order.
The estimates depend on the two pointwise sums of squares, independently
of the number of summands.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set
noncomputable section
open YangMills

open Wilson WilsonPairing WilsonResampling
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace Mirror
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
variable {ι : Type} [Fintype ι]
attribute [local instance] periodic_prob

/-- A prediction from the plane at zero and the plane at time t. -/
def twoPlanes (t : ℕ) (a b : ι → C(Configuration g l,ℂ)) :=
  predict (advance g l t) a b

omit [Fintype ι] in
theorem outer_plane {a : ι → C(Configuration g l,ℂ)}
    (u : ∀ i, InSlab 0 (a i)) (ij : ι × ι) : InSlab 0 (outer a ij) := by
  intro U V e
  simp only [outer,ContinuousMap.mul_apply,ContinuousMap.star_apply,u _ U V e]

theorem prediction_square (h : l.val = 4*L) {d n : ℕ} (p : d*(n+1) ≤ L)
    {a b : ι → C(Configuration g l,ℂ)} (u : ∀ i, InSlab 0 (a i))
    (v : ∀ i, InSlab 0 (b i)) {A B : ℝ}
    (r : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) (t : ∀ U, ∑ i, ‖b i U‖^2 ≤ B) :
    let P := fun s => twoPlanes s a b
    let Q := fun s => moment (wilsonLaw g l β ν) (P s) (P s)
    (n+1:ℝ)^2 * |Q (2*L+2*d) - Q (2*L)| ≤ |A*B| := by
  dsimp only [twoPlanes]
  rw [predict_square,predict_square,← Finset.sum_sub_distrib]
  exact opposite_slide ν β h p (outer_plane u) (outer_plane v) (outer_budget r) (outer_budget t)

theorem prediction_cross (h : l.val = 4*L) {s t : ℕ} (e : s+L+t = 4*L)
    (f : C(Configuration g l,ℂ)) (a : ι → C(Configuration g l,ℂ))
    {b : ι → C(Configuration g l,ℂ)} (v : ∀ i, InSlab 0 (b i)) :
    moment (wilsonLaw g l β ν) f (twoPlanes t a b) =
      ∑ i, rp ν β (later s (b i)) (later L (f*a i)) := by
  rw [twoPlanes,predict_moment]
  apply Finset.sum_congr rfl
  intro i _
  rw [rp_later ν β h (v i),planeCross]
  let F (U : Configuration g l) := star (b i U) * (f*a i) (advance g l (s+L) U)
  have c : Continuous F := (b i).continuous.star.mul
    ((f*a i).continuous.comp (advance g l (s+L)).continuous)
  change _ = (∫ U, F U ∂wilsonLaw g l β ν).re
  rw [← wilson_integral_advance ν β t c]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  dsimp only [F]
  rw [advance_add,e,advance_full h,ContinuousMap.mul_apply,mul_comm]

theorem prediction_difference (h : l.val = 4*L) {d : ℕ} (p : 2*d ≤ L)
    (f : C(Configuration g l,ℂ)) (a : ι → C(Configuration g l,ℂ))
    {b : ι → C(Configuration g l,ℂ)} (v : ∀ i, InSlab 0 (b i)) :
    let M := fun s => moment (wilsonLaw g l β ν) f (twoPlanes s a b)
    M (2*L) - M (2*L+2*d) =
      ∑ i, rp ν β (planeStep (L-2*d) d (b i)) (later L (f*a i)) := by
  dsimp only
  rw [prediction_cross ν β h (s := L) (by omega) f a v,
    prediction_cross ν β h (s := L-2*d) (by omega) f a v,← Finset.sum_sub_distrib]
  simp only [rp,planeStep,sub_left,Nat.sub_add_cancel p]

/-- The first-order term is controlled by the four-copy correlation of f.
There is no supremum norm of the insertion in the estimate. -/
theorem prediction_linear (h : l.val = 4*L) {d n : ℕ} (p : d*(n+2) ≤ L)
    {f : C(Configuration g l,ℂ)} (w : InSlab L f)
    {a b : ι → C(Configuration g l,ℂ)} (u : ∀ i, InSlab 0 (a i))
    (v : ∀ i, InSlab 0 (b i)) {A B : ℝ}
    (r : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) (t : ∀ U, ∑ i, ‖b i U‖^2 ≤ B) :
    let M := fun s => moment (wilsonLaw g l β ν) f (twoPlanes s a b)
    (n+1:ℝ)^2 * (M (2*L) - M (2*L+2*d))^2 ≤ 2 * B * (A * Real.sqrt (copies ν L β f)) := by
  have pos := quarter_pos h
  have ha : 0 ≤ A := le_trans (by positivity) (r 1)
  have hb : 0 ≤ B := le_trans (by positivity) (t 1)
  have x : d*n+2*d ≤ L := by rw [Nat.mul_add,Nat.mul_comm d 2] at p; exact p
  have e : L-2*d+d*(n+2) ≤ 2*L := by rw [Nat.mul_add,Nat.mul_comm d 2]; omega
  let Y := fun i => later L (f*a i)
  have y (i) : InSlab (2*L) (Y i) :=
    Rectangle.later_in (by omega) (by omega) (w.mul ((u i).mono (Nat.zero_le L)))
  have c := rp_cauchy_sum ν β h (fun i => step_inside h (s := L-2*d) (d := d)
    (by omega) (v i)) y
  have m := step_sum ν β h (show d*n ≤ L-2*d by omega) e v t
  have j : ∑ i, rp ν β (Y i) (Y i) ≤ A * Real.sqrt (copies ν L β f) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (copies_nonneg ν h β w)]
    exact seam_square ν β h w u r
  dsimp only
  rw [prediction_difference ν β h (by omega) f a v]
  apply (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul m j (Finset.sum_nonneg fun i _ => rp_nonneg ν β h (y i)) (by positivity)

/-- Moving the second plane changes the score by at most this amount.
The parameter q is the product of the two square budgets divided by
the square of the available number of steps. -/
def moveCost (q V : ℝ) := 2 * Real.sqrt (2*q*Real.sqrt V) + q

theorem prediction_score (h : l.val = 4*L) {d n : ℕ} (p : d*(n+2) ≤ L)
    {f : C(Configuration g l,ℂ)} (w : InSlab L f)
    {a b : ι → C(Configuration g l,ℂ)} (u : ∀ i, InSlab 0 (a i))
    (v : ∀ i, InSlab 0 (b i)) {A B : ℝ}
    (r : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) (t : ∀ U, ∑ i, ‖b i U‖^2 ≤ B) :
    let S := fun s => score (wilsonLaw g l β ν) f (twoPlanes s a b)
    |S (2*L) - S (2*L+2*d)| ≤ moveCost (A*B/(n+1:ℝ)^2) (copies ν L β f) := by
  let M := fun s => moment (wilsonLaw g l β ν) f (twoPlanes s a b)
  let Q := fun s => moment (wilsonLaw g l β ν) (twoPlanes s a b) (twoPlanes s a b)
  have ha : 0 ≤ A := le_trans (by positivity) (r 1)
  have hb : 0 ≤ B := le_trans (by positivity) (t 1)
  have c : |M (2*L) - M (2*L+2*d)| ≤ Real.sqrt (2*(A*B/(n+1:ℝ)^2)*Real.sqrt (copies ν L β f)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [prediction_linear ν β h p w u v r t]
  have j : |Q (2*L+2*d) - Q (2*L)| ≤ A*B/(n+1:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_nonneg (mul_nonneg ha hb)]
    exact prediction_square ν β h ((Nat.mul_le_mul_left d (Nat.le_succ _)).trans p) u v r t
  change |(2*M (2*L) - Q (2*L)) - (2*M (2*L+2*d) - Q (2*L+2*d))| ≤ _
  unfold moveCost
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp c).1,(abs_le.mp c).2,(abs_le.mp j).1,(abs_le.mp j).2]

theorem twoPlanes_outside {s : ℕ} (hs : s < l.val)
    {a b : ι → C(Configuration g l,ℂ)} (u : ∀ i, InSlab 0 (a i))
    (v : ∀ i, InSlab 0 (b i)) :
    ∀ U V, EqOn U V (front l s)ᶜ → twoPlanes s a b U = twoPlanes s a b V := by
  intro U V e
  have w : EqOn U V (front l 0 ∪ walls l 0) := by
    apply e.mono
    rintro ⟨x,i⟩ (z|⟨b,c⟩)
    · exact (Nat.not_lt_zero _ z.1).elim
    exact outside l s ⟨b,Or.inl (c.elim id id)⟩
  have j : EqOn (advance g l s U) (advance g l s V) (front l 0 ∪ walls l 0) := by
    rintro ⟨x,i⟩ (z|⟨b,c⟩)
    · exact (Nat.not_lt_zero _ z.1).elim
    have k : height x = 0 := c.elim id id
    change U (x + jump l s,i) = V (x + jump l s,i)
    apply e
    apply outside l s
    exact ⟨b,Or.inr (show height (x + jump l s) = s by rw [advance_height (by omega),k,zero_add])⟩
  simp only [twoPlanes,predict,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.star_apply,ContinuousMap.comp_apply,u _ U V w,v _ _ _ j]

/-- The enlarged region need not fill the strip between the two far
planes. Only the original conditional mean needs a good fit. -/
theorem prediction_loss (h : l.val = 4*L) {d n : ℕ} (p : d*(n+2) ≤ L)
    {S : Set (Link l)} (lo : front l (2*L) ⊆ S) (hi : S ⊆ front l (2*L+2*d))
    {f : C(Configuration g l,ℂ)} (w : InSlab L f)
    {a b : ι → C(Configuration g l,ℂ)} (u : ∀ i, InSlab 0 (a i))
    (v : ∀ i, InSlab 0 (b i)) {A B : ℝ}
    (r : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) (t : ∀ U, ∑ i, ‖b i U‖^2 ≤ B) :
    let μ := productLaw l ν
    let D := density (action g l β)
    wallLoss μ D (density_pos _) (front l (2*L)) S f ≤
      fitError μ (density_pos (action g l β)) (front l (2*L)) f (twoPlanes (2*L) a b) +
        moveCost (A*B/(n+1:ℝ)^2) (copies ν L β f) := by
  let μ := productLaw l ν
  have : μ.IsMulRightInvariant := WilsonLocal.haar_right μ
  have pos := quarter_pos h
  have m : 2*d ≤ L := by rw [Nat.mul_add,Nat.mul_comm d 2] at p; omega
  have j := fit_comparison μ (density_pos (action g l β)) lo f
    (twoPlanes_outside (by omega) u v)
    (fun U V e => twoPlanes_outside (show 2*L+2*d < l.val by omega) u v U V
      (e.mono (compl_subset_compl.mpr hi)))
  have k := prediction_score ν β h p w u v r t
  rw [law_eq] at k
  exact j.trans (add_le_add le_rfl (le_trans (le_abs_self _) k))

/-- A translated half-box fits in the enlarged front, including when
the requested shift is odd. -/
theorem slide_front {s d : ℕ} (hs : s ≤ 2*d) (k : 2*L+2*d < l.val) :
    front l (2*L) ∪ (slide (jump l s) '' front l (2*L)) ⊆ front l (2*L+2*d) := by
  rintro _ (⟨a,b⟩|⟨⟨x,i⟩,⟨a,b⟩,rfl⟩)
  · exact ⟨lt_of_lt_of_le a (Nat.le_add_right _ _),b⟩
  change height x < 2*L at a
  change 0 < height x ∨ i = timeAxis at b
  change height (x+jump l s) < _ ∧ (0 < height (x+jump l s) ∨ i = timeAxis)
  rw [advance_height (by omega)]
  exact ⟨by omega,b.imp_left (fun _ => by omega)⟩

end Mirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.prediction_square
#print axioms WilsonPublicCheck.Mirror.prediction_linear
#print axioms WilsonPublicCheck.Mirror.prediction_score
#print axioms WilsonPublicCheck.Mirror.prediction_loss
