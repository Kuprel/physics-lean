import math.SourceInsertion
import math.AnalyticSelection
import math.LocalSourceRecovery
import math.CommonTest

/-!
# Local one-insertion recovery from real source amplitudes

Allow different incoming vectors and different final covectors in
the two models. Equality for smooth real tests in an open set implies
equality with a single unsmeared insertion anywhere in that set.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open ScatteringResponse MeasureTheory Set Filter Topology AnalyticSelection
open scoped ContDiff

variable {X H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K} {P : H →L[ℂ] ℂ} {Q : K →L[ℂ] ℂ} {S : Set (ℝ × X)}

def Tests (S : Set (ℝ × X)) (F : Stone.Flow H) (A : X → H →L[ℂ] H) (v : H) (P : H →L[ℂ] ℂ)
    (G : Stone.Flow K) (B : X → K →L[ℂ] K) (w : K) (Q : K →L[ℂ] ℂ) :=
  ∀ (g : ℝ × X → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g), tsupport g ⊆ S →
    P (out F (smear (realTest hg hk) A) v) = Q (out G (smear (realTest hg hk) B) w)

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem Tests.scaled (e : Tests S F A v P G B w Q) {g : ℝ × X → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ S) (t : ℝ) :
    P (out F ((t:ℂ) • smear (realTest hg hk) A) v) =
      Q (out G ((t:ℂ) • smear (realTest hg hk) B) w) := by
  have h : ContDiff ℝ ∞ (fun q => t * g q) := contDiff_const.mul hg
  have k : HasCompactSupport (fun q => t * g q) := hk.mul_left
  have a : realTest h k = scale (realTest hg hk) t :=
    Subtype.ext (funext fun q => Complex.ofReal_mul t (g q))
  rw [← smear_scale, ← smear_scale, ← a]
  exact e _ h k (tsupport_mul_subset_right.trans hs)

theorem Tests.first (e : Tests S F A v P G B w Q) (ha : Continuous A) (hb : Continuous B)
    {g : ℝ × X → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ S) :
    (∫ t, ∫ x, (realTest hg hk).val (t,x) * insertAt F P A t x v) =
    ∫ t, ∫ x, (realTest hg hk).val (t,x) * insertAt G Q B t x w := by
  let J := realTest hg hk
  obtain ⟨R,hr,off⟩ := covered J
  have a := matrix_series F P v (smear_regular J ha) (smear_off J A off)
  have b := matrix_series G Q w (smear_regular J hb) (smear_off J B off)
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [← matrix_first F P v ha hr off, ← matrix_first G Q w hb hr off]
  by_contra h
  obtain ⟨t,ht⟩ := (dense_real (all_of_series a) (all_of_series b) (ne_of_coeff a b h)).nonempty
  exact ht (e.scaled hg hk hs t)

theorem out_zero (F : Stone.Flow H) (v : H) : out F 0 v = v := by
  have h : SchrodingerMath.Series.Regular (0 : ℝ → H →L[ℂ] H) := fun _ => continuous_const
  rw [at_radius F _ h (R := 0) (fun _ _ => rfl), evolve, neg_zero,
    SchrodingerMath.Series.initial _ _ (regular F _ h)]

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem Tests.initial (e : Tests S F A v P G B w Q) : P v = Q w := by
  have h := e.scaled (g := 0) contDiff_const HasCompactSupport.zero (by simp) 0
  simpa [out_zero] using h

theorem LocalAgreement.tests (ha : Continuous A) (hb : Continuous B)
    (e : LocalAgreement S (functional F A v) (functional G B w)) :
    Tests S F A v (innerSL ℂ v) G B w (innerSL ℂ w) := by
  intro g hg hk hs
  let J := realTest hg hk
  obtain ⟨R,_,off⟩ := covered J
  have a := all_of_series (expansion F v ha off)
  have b := all_of_series (expansion G w hb off)
  have k := congrFun (a.eq_of_frequently_eq b (e g hg hk hs)) 1
  have one : scale J 1 = J := Subtype.ext (funext fun _ => one_mul _)
  rw [one] at k
  exact k

variable [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]

theorem Tests.point (e : Tests S F A v P G B w Q) (ha : Continuous A) (hb : Continuous B)
    {q : ℝ × X} (hs : S ∈ 𝓝 q) :
    insertAt F P A q.1 q.2 v = insertAt G Q B q.1 q.2 w := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hs
  by_contra h
  obtain ⟨g,hg,hk,hd,ne⟩ := SmoothMixture.test_at (insert_cont F P v ha) (insert_cont G Q w hb)
    (p := q) (fun k => h k.eq_of_nhds) hr
  apply ne
  rw [insertion_integral F P v ha hg hk, insertion_integral G Q w hb hg hk]
  exact e.first ha hb hg hk (hd.trans sub)

end
end Theory.SpatialSource
