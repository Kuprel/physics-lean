import FromAxioms.MassiveModes

/-!
# Spacelike decay separates different masses

At distance 1+t the spectrum above n has an extra suppression of at
least exp(−nt). For m < c < n a nonempty open part of the lighter shell
has energy below c. Its contribution rules out proportional kernels at
all distances, even when the overall normalizations are unknown.
-/
namespace FromAxioms.ShellSeparation
noncomputable section
open MeasureTheory Set SpectralBoost MassiveModes Filter

variable {m n c t : ℝ}

theorem gap {p : Mom} (hp : p ∈ region n) : n ≤ energy p := by
  unfold energy
  nlinarith [hp.1,hp.2.1,hp.2.2,sq_nonneg (p.1-p.2)]

theorem upper (n : ℝ) (ht : 0 < t) :
    mass (spectrum n) (1+t) ≤ Real.exp (-t*n) * mass (spectrum n) 1 := by
  change (∫ p in region n, damp (1+t) p) ≤ Real.exp (-t*n) * ∫ p in region n, damp 1 p
  rw [← integral_const_mul]
  apply setIntegral_mono_on (finite n (by positivity))
    ((finite n one_pos).const_mul _) (isOpen_region n).measurableSet
  intro p hp
  rw [damp,damp,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (gap hp) ht.le]

def band (m c : ℝ) := region m ∩ {p | energy p < c}

theorem band_open (m c : ℝ) : IsOpen (band m c) :=
  (isOpen_region m).inter (isOpen_lt (show Continuous energy by unfold energy; fun_prop)
    continuous_const)

def weight (m c : ℝ) := ∫ p in band m c, damp 1 p

theorem weight_pos (hm : 0 ≤ m) (hc : m < c) : 0 < weight m c := by
  have h : IntegrableOn (damp 1) (region m) := finite m one_pos
  have hs : Function.support (damp 1) = univ := eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [weight,integral_pos_iff_support_of_nonneg (show 0 ≤ damp 1 from fun _ => (Real.exp_pos _).le)
    (h.mono_set (show band m c ⊆ region m from inter_subset_left)),hs,Measure.restrict_apply_univ]
  apply (band_open m c).measure_pos volume
  have h₀ : 0 < (m+c)/4 := by linarith
  refine ⟨((m+c)/4,(m+c)/4),⟨h₀,h₀,?_⟩,?_⟩
  · dsimp
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < 3*m+c by linarith)]
  · change (m+c)/4 + (m+c)/4 < c
    linarith

theorem lower (m c : ℝ) (ht : 0 < t) :
    Real.exp (-t*c) * weight m c ≤ mass (spectrum m) (1+t) := by
  have h : IntegrableOn (damp 1) (region m) := finite m one_pos
  have h' : IntegrableOn (damp (1+t)) (region m) := finite m (by positivity)
  have he : band m c ⊆ region m := inter_subset_left
  apply le_trans _ (setIntegral_mono_set h' (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    (Eventually.of_forall he))
  rw [weight,← integral_const_mul]
  apply setIntegral_mono_on ((h.mono_set he).const_mul _) (h'.mono_set he) (band_open m c).measurableSet
  intro p hp
  rw [damp,damp,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (show energy p ≤ c from hp.2.le) ht.le]

theorem distinguish (hm : 0 ≤ m) (h : m < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ b * mass (spectrum n) r < a * mass (spectrum m) r := by
  let c := (m+n)/2
  have hc : m < c := by unfold c; linarith
  have hd : 0 < n-c := by unfold c; linarith
  have hA := mul_pos ha (weight_pos hm hc)
  have hB := mul_pos hb (positive n one_pos)
  let t := (b * mass (spectrum n) 1 / (a * weight m c)) / (n-c)
  have ht : 0 < t := div_pos (div_pos hB hA) hd
  refine ⟨1+t, by positivity, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (upper n ht) hb.le)
    (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (lower m c ht) ha.le))⟩
  have hk : b * mass (spectrum n) 1 < Real.exp (t*(n-c)) * (a * weight m c) := by
    rw [← div_lt_iff₀ hA]
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    rw [show t * (n-c) = _ from div_mul_cancel₀ _ hd.ne']
    linarith
  have hu := mul_lt_mul_of_pos_left hk (Real.exp_pos (-t*n))
  rw [← mul_assoc _ (Real.exp (t*(n-c))),← Real.exp_add,show -t*n + t*(n-c) = -t*c by ring] at hu
  convert hu using 1 <;> ring

theorem unique (hm : 0 ≤ m) (hn : 0 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : ∀ r : ℝ, 0 < r → a * mass (spectrum m) r = b * mass (spectrum n) r) :
    m = n ∧ a = b := by
  rcases lt_trichotomy m n with h|rfl|h
  · obtain ⟨r,hr,he⟩ := distinguish hm h ha hb
    exact False.elim (he.ne (e r hr).symm)
  · exact ⟨rfl, mul_right_cancel₀ (positive m one_pos).ne' (e 1 one_pos)⟩
  · obtain ⟨r,hr,he⟩ := distinguish hn h hb ha
    exact False.elim (he.ne (e r hr))

end
end FromAxioms.ShellSeparation
