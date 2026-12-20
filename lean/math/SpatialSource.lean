import math.CompactDrive

/-!
# Smooth compact sources on spacetime

Independent spatial tests at different times are allowed. Uniform
compactness of the spatial support gives continuous operator integrals
without any global volume bound on space.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ContDiff

abbrev Source (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  {J : ℝ × X → ℂ // ContDiff ℝ ∞ J ∧ HasCompactSupport J}

def silent (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Source X :=
  ⟨0, contDiff_const, HasCompactSupport.zero⟩

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] (J : Source X)

def Covers (R : ℝ) := ∀ t, R ≤ |t| → ∀ x, J.val (t,x) = 0

theorem covered : ∃ R : ℝ, 0 < R ∧ Covers J R := by
  obtain ⟨r,hr,sub⟩ := (J.property.2.isCompact.image continuous_fst).isBounded.subset_closedBall_lt 0 0
  refine ⟨r+1, by linarith, fun t ht x => image_eq_zero_of_notMem_tsupport ?_⟩
  intro e
  have ht' : |t| ≤ r := by
    simpa [Metric.mem_closedBall, Real.norm_eq_abs] using sub (mem_image_of_mem Prod.fst e)
  linarith

def region := Prod.snd '' tsupport J.val
theorem compact : IsCompact (region J) := J.property.2.isCompact.image continuous_snd
theorem away (t : ℝ) {x : X} (h : x ∉ region J) : J.val (t,x) = 0 :=
  image_eq_zero_of_notMem_tsupport (fun e => h (mem_image_of_mem Prod.snd e))

theorem slice_cont (t : ℝ) : Continuous (fun x => J.val (t,x)) :=
  J.property.1.continuous.comp (continuous_const.prodMk continuous_id)

theorem slice_compact (t : ℝ) : HasCompactSupport (fun x => J.val (t,x)) :=
  HasCompactSupport.intro (compact J) fun _ hx => away J t hx

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

theorem slice_int (t : ℝ) : Integrable (fun x => J.val (t,x)) :=
  (slice_cont J t).integrable_of_hasCompactSupport (slice_compact J t)

theorem continuous_integral [NormedSpace ℝ E] {f : ℝ → X → E}
    (h : Continuous f.uncurry) (q : ∀ t x, x ∉ region J → f t x = 0) :
    Continuous (fun t => ∫ x, f t x) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (compact J) h.continuousOn (fun t x _ => q t x)

def cost (f : X → ℝ) (t : ℝ) := ∫ x, ‖J.val (t,x)‖ * f x

theorem cost_cont {f : X → ℝ} (h : Continuous f) : Continuous (cost J f) := by
  refine continuous_integral J (f := fun t x => ‖J.val (t,x)‖ * f x)
    (J.property.1.continuous.norm.mul (h.comp continuous_snd)) ?_
  intro t x hx
  simp [away J t hx]

theorem cost_int {f : X → ℝ} (h : Continuous f) (t : ℝ) :
    Integrable (fun x => ‖J.val (t,x)‖ * f x) :=
  ((slice_cont J t).norm.mul h).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (compact J) fun x hx => by simp [away J t hx])

variable [NormedSpace ℂ E]
def smear (A : X → E) (t : ℝ) := ∫ x, J.val (t,x) • A x

theorem smear_cont {A : X → E} (h : Continuous A) : Continuous (smear J A) := by
  refine continuous_integral J (f := fun t x => J.val (t,x) • A x)
    (J.property.1.continuous.smul (h.comp continuous_snd)) ?_
  intro t x hx
  simp [away J t hx]

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem smear_off (A : X → E) {R : ℝ} (h : Covers J R) (t : ℝ) (ht : R ≤ |t|) :
    smear J A t = 0 := by simp [smear, h t ht]

theorem smear_int {A : X → E} (h : Continuous A) (t : ℝ) :
    Integrable (fun x => J.val (t,x) • A x) :=
  ((slice_cont J t).smul h).integrable_of_hasCompactSupport (slice_compact J t).smul_right

theorem smear_bound {A : X → E} (ha : ∀ x, ‖A x‖ ≤ 1) (t : ℝ) :
    ‖smear J A t‖ ≤ cost J (fun _ => 1) t := by
  simp only [smear, cost, mul_one]
  refine norm_integral_le_of_norm_le (slice_int J t).norm (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ha x)

end
end Theory.SpatialSource
