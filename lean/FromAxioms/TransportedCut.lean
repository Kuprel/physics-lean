import FromAxioms.HorizonFlow

/-!
# The induced area element on a cut transported by the generator flow

A point of the reference cut with coordinates x is transported by
affine time a(x). Compute the full differential of this map, including
the derivative of a. The term along the generator is in the radical
of the horizon metric and drops out of the pullback.
-/
namespace FromAxioms.HorizonCuts.SmoothFlow
open Matrix
noncomputable section
variable (F : SmoothFlow) {a : Transverse → ℝ}

def chart (a : Transverse → ℝ) (x : Transverse) := F.move (a x,F.cut x)
def screenMap (a : Transverse → ℝ) : Screen :=
  LinearMap.toMatrix' (((F.read (a 0)).comp (fderiv ℝ (F.chart a) 0)).toLinearMap)
def induced (a : Transverse → ℝ) : Screen :=
  Matrix.of fun i j =>
    F.read (a 0) (fderiv ℝ (F.chart a) 0 (Pi.single i 1)) ⬝ᵥ
    F.read (a 0) (fderiv ℝ (F.chart a) 0 (Pi.single j 1))

theorem chart_diff (ha : DifferentiableAt ℝ a 0) (ht : 0 ≤ a 0) :
    HasFDerivAt (F.chart a) ((F.D (a 0)).comp ((fderiv ℝ a 0).prod F.C)) 0 := by
  have h : HasFDerivAt F.move (F.D (a 0)) (a 0,F.cut 0) := by
    rw [F.origin]; exact F.diff _ ht
  exact h.comp (f:=fun x => (a x,F.cut x)) 0 (ha.hasFDerivAt.prodMk F.cut_diff)

theorem tangent (ha : DifferentiableAt ℝ a 0) (ht : 0 ≤ a 0) (w : Transverse) :
    fderiv ℝ (F.chart a) 0 w = (fderiv ℝ a 0 w) • F.k (a 0) + F.A (a 0) (F.C w) := by
  rw [(F.chart_diff ha ht).fderiv]
  change F.D (a 0) (fderiv ℝ a 0 w,F.C w) = _ + F.D (a 0) (0,F.C w)
  rw [k,← map_smul,← map_add]
  simp

theorem drop_tilt (ha : DifferentiableAt ℝ a 0) (ht : 0 ≤ a 0) :
    F.screenMap a = F.J (a 0) := by
  apply Matrix.mulVec_injective
  funext w
  rw [screenMap,LinearMap.toMatrix'_mulVec,F.apply_J]
  change F.read _ (fderiv ℝ (F.chart a) 0 w) = _
  rw [F.tangent ha ht,map_add,k,(F.radical _ ht _).mpr ⟨fderiv ℝ a 0 w,rfl⟩,zero_add]

theorem area_element (ha : DifferentiableAt ℝ a 0) (ht : 0 ≤ a 0) :
    Real.sqrt (F.induced a).det = |(F.J (a 0)).det| := by
  have e : F.induced a = (F.screenMap a)ᵀ * F.screenMap a := by
    ext i j
    simp only [induced,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
      screenMap,LinearMap.toMatrix'_apply,dotProduct]
    rfl
  rw [e,det_mul,det_transpose,← sq,Real.sqrt_sq_eq_abs,F.drop_tilt ha ht]
end
end FromAxioms.HorizonCuts.SmoothFlow
