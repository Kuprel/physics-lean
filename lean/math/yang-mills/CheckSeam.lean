import CheckSlide
import CheckForm

/-!
# Reflection through the middle of two Wilson walls

An insertion near the first wall can be multiplied by any family
of functions of that wall. A second reflection controls the sum of
their squared reflected norms by one four-copy correlation. The
constant does not count the number of functions.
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

def rp (f j : C(Configuration g l,ℂ)) :=
  reflect (wilsonLaw g l β ν) (reversal g l) f j

theorem rp_nonneg (h : l.val = 4*L) {f : C(Configuration g l,ℂ)}
    (v : InSlab (2*L) f) : 0 ≤ rp ν β f f :=
  reflection_positive ν β (by omega : l.val = 2*(2*L)) f v

theorem rp_bound (h : l.val = 4*L) {f j : C(Configuration g l,ℂ)}
    (v : InSlab (2*L) f) (w : InSlab (2*L) j) :
    (rp ν β f j)^2 ≤ rp ν β f f * rp ν β j j := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  have a (r : ℝ) : 0 ≤ rp ν β j j * (r*r) + (-2*rp ν β f j) * r + rp ν β f f := by
    have b : InSlab (2*L) (f - r • j) := by
      intro U V e
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,v U V e,w U V e]
    have t := rp_nonneg ν β h b
    unfold rp at *
    rw [sub_left,sub_right,scale_left,sub_right,scale_right,scale_right,
      reflect_swap ν l β j f] at t
    linarith only [t]
  have b := discrim_le_zero a
  unfold discrim at b
  linarith only [b]

theorem InSlab.mul {s : ℕ} {a b : C(Configuration g l,ℂ)} (u : InSlab s a)
    (v : InSlab s b) : InSlab s (a*b) :=
  fun U V e => congrArg₂ (· * ·) (u U V e) (v U V e)

theorem InSlab.plane {a : C(Configuration g l,ℂ)} (u : InSlab 0 a)
    (h : l.val = 4*L) (U : Configuration g l) : a (timeMirrorLinks U) = a U := by
  apply u
  apply (fixed_walls (show l.val = 2*(2*L) by omega) U).mono
  rintro e (b|⟨c,d⟩)
  · exact (Nat.not_lt_zero _ b.1).elim
  · exact ⟨c,Or.inl (d.elim id id)⟩

theorem InSlab.turn (h : l.val = 4*L) {a : C(Configuration g l,ℂ)}
    (u : InSlab (2*L) a) : InSlab (2*L) (reversedArc (2*L) a) := by
  intro U V e
  have t := quarter_pos h
  apply congrArg (starRingEnd ℂ)
  apply u
  rintro ⟨x,i⟩ hx
  have j : (origin i x + jump l (2*L),i) ∈ front l (2*L) ∪ walls l (2*L) := by
    have m := advance_back_height h (show 2*L < l.val by omega) hx
    by_cases v : i = timeAxis
    · subst i
      rw [temporal_closed,m,if_pos rfl]
      omega
    rw [spatial_closed _ _ v,m,if_neg v]
    omega
  change timeMirrorLinks (advance g l (2*L) U) (x,i) = timeMirrorLinks (advance g l (2*L) V) (x,i)
  have w : advance g l (2*L) U (bonds l (x,i)) = advance g l (2*L) V (bonds l (x,i)) := e j
  rw [mirror_link,mirror_link,w]

def opposedPair (L : ℕ) (a : C(Configuration g l,ℂ)) := a * reversedArc (2*L) a

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem opposed_copies (h : l.val = 4*L) (a : C(Configuration g l,ℂ)) :
    rp ν β (opposedPair L a) (opposedPair L a) = copies ν L β a := by
  rw [rp,reflect,copies_value,together]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  change conj (a (timeMirrorLinks U) *
    conj (a (timeMirrorLinks (advance g l (2*L) (timeMirrorLinks U))))) *
    (a U * conj (a (timeMirrorLinks (advance g l (2*L) U)))) =
    a U * conj (a (timeMirrorLinks U)) * (a (advance g l (2*L) U) *
      conj (a (timeMirrorLinks (advance g l (2*L) U))))
  rw [advance_half h,twice_links,map_mul,starRingEnd_self_apply]
  ring

theorem opposed_weight (h : l.val = 4*L) {a : C(Configuration g l,ℂ)} (v : InSlab 0 a)
    (f : C(Configuration g l,ℂ)) :
    rp ν β (later L (f*a)) (later L (f*a)) =
      rp ν β (star (opposedPair L a)) (opposedPair L f) := by
  let A (U : Configuration g l) := star (star (opposedPair L a) (timeMirrorLinks U)) *
    opposedPair L f U
  have c : Continuous A :=
    (((star (opposedPair L a)).continuous.comp (reversal g l).continuous).star).mul
      (opposedPair L f).continuous
  unfold rp reflect
  change _ = (∫ U, A U ∂wilsonLaw g l β ν).re
  rw [← wilson_integral_advance ν β L c]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  let V := advance g l L U
  have b : advance g l L (timeMirrorLinks U) = timeMirrorLinks (advance g l (2*L) V) := by
    rw [advance_complement h (show L+(2*L+L) = 4*L by omega)]
    unfold V
    rw [advance_add]
  change conj (f (advance g l L (timeMirrorLinks U)) * a (advance g l L (timeMirrorLinks U))) *
    (f V * a V) = conj (conj (a (timeMirrorLinks V) *
      conj (a (timeMirrorLinks (advance g l (2*L) (timeMirrorLinks V)))))) *
      (f V * conj (f (timeMirrorLinks (advance g l (2*L) V))))
  rw [b,v.plane h,v.plane h,advance_half h,twice_links,starRingEnd_self_apply,map_mul]
  ring

variable {ι : Type} [Fintype ι]

omit [ν.IsHaarMeasure] in
theorem rp_sum (a : ι → C(Configuration g l,ℂ)) (f : C(Configuration g l,ℂ)) :
    rp ν β (∑ i, a i) f = ∑ i, rp ν β (a i) f := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  simp only [rp,reflect,ContinuousMap.sum_apply,star_sum,Finset.sum_mul,
    integral_finsetSum _ (fun i _ => prod_int (wilsonLaw g l β ν) (reversal g l) (a i) f),
    Complex.re_sum]

omit [ν.IsHaarMeasure] in
theorem rp_upper {a : C(Configuration g l,ℂ)} {A : ℝ} (v : ∀ U, ‖a U‖ ≤ A) :
    rp ν β a a ≤ A^2 := by
  have : IsProbabilityMeasure (wilsonLaw g l β ν) := by
    rw [law_eq]
    exact tilt_prob _ _ (density_pos _)
  apply (Complex.re_le_norm _).trans
  have b (U : Configuration g l) : ‖star (a (reversal g l U)) * a U‖ ≤ A^2 := by
    rw [norm_mul,norm_star,sq]
    exact mul_le_mul (v _) (v _) (norm_nonneg _) ((norm_nonneg _).trans (v U))
  simpa using norm_integral_le_of_norm_le_const
    (ae_of_all (wilsonLaw g l β ν) b)

theorem pair_norm {a : ι → C(Configuration g l,ℂ)} {A : ℝ}
    (v : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) (L : ℕ) (U : Configuration g l) :
    ‖(∑ i, star (opposedPair L (a i))) U‖ ≤ A := by
  let V := timeMirrorLinks (advance g l (2*L) U)
  rw [ContinuousMap.sum_apply]
  apply (norm_sum_le _ _).trans
  simp only [ContinuousMap.star_apply,norm_star,opposedPair,ContinuousMap.mul_apply,
    reversedArc,ContinuousMap.coe_mk,norm_mul,RCLike.norm_conj]
  change ∑ i, ‖a i U‖ * ‖a i V‖ ≤ A
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i U‖) (fun i => ‖a i V‖)
  have t := mul_le_mul (v U) (v V) (by positivity) (le_trans (by positivity) (v U))
  exact le_of_sq_le_sq (by rw [sq A]; exact b.trans t) (le_trans (by positivity) (v U))

theorem seam_square (h : l.val = 4*L)
    {f : C(Configuration g l,ℂ)} (v : InSlab L f)
    {a : ι → C(Configuration g l,ℂ)} (w : ∀ i, InSlab 0 (a i)) {A : ℝ}
    (p : ∀ U, ∑ i, ‖a i U‖^2 ≤ A) :
    (∑ i, rp ν β (later L (f*a i)) (later L (f*a i)))^2 ≤ A^2 * copies ν L β f := by
  let Y := ∑ i, star (opposedPair L (a i))
  have y : InSlab (2*L) Y := by
    intro U V e
    simp only [Y,ContinuousMap.sum_apply,ContinuousMap.star_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg star ?_
    have t : InSlab (2*L) (a i) := (w i).mono (by omega)
    exact (t.mul (t.turn h)) U V e
  have z : InSlab (2*L) f := v.mono (by omega)
  have r := rp_bound ν β h y (z.mul (z.turn h))
  change (rp ν β Y (opposedPair L f))^2 ≤ rp ν β Y Y *
    rp ν β (opposedPair L f) (opposedPair L f) at r
  rw [opposed_copies ν β h] at r
  have d := mul_le_mul_of_nonneg_right (rp_upper ν β (pair_norm p L))
    (copies_nonneg ν h β v)
  simp only [opposed_weight ν β h (w _)]
  rw [← rp_sum ν β (fun i => star (opposedPair L (a i)))]
  exact r.trans d

end Mirror

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Mirror.seam_square
