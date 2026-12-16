import FromAxioms.NullIndex

/-!
# Area measure of cuts in a regular null-generator chart

Use a parallel null frame and a generator label space with transverse
reference measure μ. An affine graph adds a component along the null
generator to each tangent, which drops out of the induced two-metric.
The birth time of a label determines which cuts it meets. No smoothness
of the birth set is needed.
-/
namespace FromAxioms.HorizonCuts
open Matrix Set MeasureTheory
noncomputable section

def pairing (u v : ℝ × ℝ × Transverse) :=
  -(u.1*v.2.1 + u.2.1*v.1) + u.2.2 ⬝ᵥ v.2.2

def tangent (J : Screen) (tilt : Transverse) (i : Fin 2) : ℝ × ℝ × Transverse :=
  (tilt i,0,fun k => J k i)

def metric (J : Screen) (tilt : Transverse) : Screen :=
  Matrix.of fun i j => pairing (tangent J tilt i) (tangent J tilt j)

theorem graph_area (J : Screen) (tilt : Transverse) :
    Real.sqrt (metric J tilt).det = |J.det| := by
  have e : metric J tilt = Jᵀ * J := by
    ext i j
    simp [metric,tangent,pairing,dotProduct,Matrix.mul_apply]
  rw [e,det_mul,det_transpose,← sq,Real.sqrt_sq_eq_abs]

/-- The index hypothesis concerns all finite segments of the generator.
Nonvanishing determinant and twist freedom are conclusions. -/
structure FutureRegular (R : NormalRay) : Prop where
  data : ∀ t, 0 ≤ t → R.RegularData t
  index : ∀ L, 0 ≤ L → Minimizing (R.V 0) R.K L
  convergence : ∀ t, 0 ≤ t → 0 ≤ (R.K t).trace

namespace FutureRegular
variable {R : NormalRay}

theorem orientation (h : FutureRegular R) (s : ℝ) (hs : 0 ≤ s) : 0 < (R.J s).det := by
  have cd : Continuous (fun A : Screen => A.det) := continuous_id.matrix_det
  have hc : ContinuousOn (fun t => (R.J t).det) (Icc 0 s) := by
    intro t ht
    exact (cd.continuousAt.comp (Raychaudhuri.continuousAt_of_hasDerivAt (h.data t ht.1).normal.velocity)).continuousWithinAt
  by_contra! e
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hs hc (show (0:ℝ) ∈ Icc (R.J s).det (R.J 0).det
    from ⟨e,by simp [R.initial]⟩)
  exact R.no_focal (show t ∈ Ico 0 (s+1) from ⟨ht.1,ht.2.trans_lt (lt_add_one s)⟩)
    (fun u hu => h.data u hu.1) (h.index _ (by positivity)) hz

def generator (h : FutureRegular R) : Generator :=
  ⟨R.J,R.V,R.K,fun t ht => (h.data t ht).normal,h.orientation,
    fun _ ht => R.symmetric ht fun u hu => h.data u hu.1,h.convergence⟩

theorem compare (h : FutureRegular R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (u v : Transverse) :
    Real.sqrt (metric (R.J s) u).det ≤ Real.sqrt (metric (R.J t) v).det := by
  rw [graph_area,graph_area,abs_of_pos (h.orientation s hs),
    abs_of_pos (h.orientation t (hs.trans hst))]
  exact h.generator.area hs (hs.trans hst) hst
end FutureRegular

variable {X : Type*} [MeasurableSpace X]
def labels (born time : X → ℝ) := {x | born x ≤ time x}
def jacobian (R : X → NormalRay) (born time : X → ℝ) (tilt : X → Transverse) (x : X) :=
  Real.sqrt (metric ((R x).J (time x - born x)) (tilt x)).det

/-- Includes the area of generators which entered after the first cut.
Restrict μ to any measurable patch for the local comparison. -/
theorem area_gain (μ : Measure X) (R : X → NormalRay) (born a b : X → ℝ)
    (u v : X → Transverse) (ho : ∀ x, a x ≤ b x)
    (reg : ∀ x ∈ labels born a, FutureRegular (R x))
    (hm : MeasurableSet (labels born a))
    (hi : IntegrableOn (jacobian R born a u) (labels born a) μ)
    (hj : IntegrableOn (jacobian R born b v) (labels born b) μ) :
    (∫ x in labels born a, jacobian R born a u x ∂μ) +
      (∫ x in labels born b \ labels born a, jacobian R born b v x ∂μ) ≤
      ∫ x in labels born b, jacobian R born b v x ∂μ := by
  have sub : labels born a ⊆ labels born b := fun x hx => le_trans hx (ho x)
  have he := setIntegral_mono_on hi (hj.mono_set sub) hm fun x hx =>
    (reg x hx).compare (sub_nonneg.mpr hx) (sub_le_sub (ho x) le_rfl)
      (u x) (v x)
  rw [setIntegral_sdiff hm hj sub]
  linarith
end
end FromAxioms.HorizonCuts
