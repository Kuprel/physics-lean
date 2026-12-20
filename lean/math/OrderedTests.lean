import math.TransitionTests
import math.OrderedScattering

/-!
# Keeping the earlier source arbitrary

Split an open time window at an interior cut. Appending a later
test and extracting its linear coefficient changes the observing
covector by one point insertion. Equality still holds for every
earlier source. This is the induction step for longer products.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open ScatteringResponse MeasureTheory Set Topology
open scoped ContDiff

variable {X H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K} {P : H →L[ℂ] ℂ} {Q : K →L[ℂ] ℂ}
    {a b c : ℝ} {D : Set X} {f g : ℝ × X → ℝ}

theorem smear_add (ha : Continuous A) (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    smear (realTest (hf.add hg) (kf.add kg)) A =
      smear (realTest hf kf) A + smear (realTest hg kg) A := by
  funext t
  rw [Pi.add_apply, smear, smear, smear, ← integral_add (smear_int _ ha t) (smear_int _ ha t)]
  simp only [realTest, Complex.ofReal_add, add_smul]

theorem out_add (ha : Continuous A) (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) (l : tsupport f ⊆ Ioo a c ×ˢ D)
    (r : tsupport g ⊆ Ioo c b ×ˢ D) :
    out F (smear (realTest (hf.add hg) (kf.add kg)) A) v =
      out F (smear (realTest hg kg) A) (out F (smear (realTest hf kf) A) v) := by
  rw [smear_add ha hf kf hg kg]
  obtain ⟨_,_,x⟩ := covered (realTest hf kf)
  obtain ⟨_,_,y⟩ := covered (realTest hg kg)
  apply ordered_out F (smear_regular _ ha) (smear_regular _ ha) (c := c) _ _
    (smear_off _ A x) (smear_off _ A y)
  · intro t ht
    have z (u : X) : f (t,u) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht.not_gt (l h).1.2
    simp [smear,realTest,z]
  · intro t ht
    have z (u : X) : g (t,u) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht.not_gt (r h).1.1
    simp [smear,realTest,z]

theorem Tests.prepare (e : Tests (Ioo a b ×ˢ D) F A v P G B w Q)
    (ha : Continuous A) (hb : Continuous B) (ac : a < c) (cb : c < b)
    (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) (l : tsupport f ⊆ Ioo a c ×ˢ D) :
    Tests (Ioo c b ×ˢ D) F A (out F (smear (realTest hf kf) A) v) P
      G B (out G (smear (realTest hf kf) B) w) Q := by
  intro g hg kg r
  rw [← out_add ha hf kf hg kg l r, ← out_add hb hf kf hg kg l r]
  apply e
  refine (tsupport_add f g).trans (union_subset (l.trans ?_) (r.trans ?_))
  · exact prod_mono (Ioo_subset_Ioo le_rfl cb.le) Subset.rfl
  · exact prod_mono (Ioo_subset_Ioo ac.le le_rfl) Subset.rfl

variable [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]

theorem Tests.insert (e : Tests (Ioo a b ×ˢ D) F A v P G B w Q)
    (ha : Continuous A) (hb : Continuous B) (ac : a < c) {t : ℝ} (ht : t ∈ Ioo c b)
    {x : X} (hx : D ∈ 𝓝 x) :
    Tests (Ioo a c ×ˢ D) F A v (insertAt F P A t x) G B w (insertAt G Q B t x) := by
  intro f hf kf l
  exact (e.prepare ha hb ac (ht.1.trans ht.2) hf kf l).point ha hb
    (q := (t,x)) (prod_mem_nhds (isOpen_Ioo.mem_nhds ht) hx)

end
end Theory.SpatialSource
