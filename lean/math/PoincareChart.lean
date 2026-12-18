import math.SharpMass

/-!
# Ambient coordinates for the double cover of the Poincaré group

Use four translations and the entries of the spinor. Matrix products
extend the group law to a smooth map on the surrounding vector spaces.
No global system of six real angles on the Lorentz group is required.
-/
namespace Theory.PoincareDomain
open SpinFrame SpinPoincare Matrix Topology
open scoped Matrix.Norms.Operator ContDiff
noncomputable section

abbrev Ambient := Four × Mat

def point (g : Lifted) : Ambient := (g.shift, mat g.linear)

theorem embedding : IsClosedEmbedding point :=
  (IsClosedEmbedding.id.prodMap (Matrix.SpecialLinearGroup.isClosedEmbedding_val
    (n := Fin 2) (R := ℂ))).comp (coordinates spinFrames).isClosedEmbedding

theorem cont : Continuous point := embedding.continuous

theorem one : point 1 = (0,1) := rfl

def starMat : Mat →L[ℝ] Mat := LinearMap.toContinuousLinearMap
  { toFun := conjTranspose
    map_add' := conjTranspose_add
    map_smul' := fun r a => by simp }

def action (A : Mat) (p : Four) := unpack (A * pack p * starMat A)

def times (z w : Ambient) : Ambient := (z.1 + action z.2 w.1, z.2*w.2)

theorem point_mul (g h : Lifted) : point (g*h) = times (point g) (point h) := by
  change (g.shift + matrix g.linear *ᵥ h.shift, mat (g.linear*h.linear)) = _
  rw [matrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem act_id (p : Four) : action 1 p = p := by
  change unpack (1 * pack p * (1 : Mat)ᴴ) = p
  rw [conjTranspose_one, one_mul, mul_one, unpack_pack]

theorem times_smooth : ContDiff ℝ ∞ (fun z : Ambient × Ambient => times z.1 z.2) := by
  let k := pack.toContinuousLinearMap
  let u := unpack.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun z : Ambient × Ambient =>
    (z.1.1 + u (z.1.2 * k z.2.1 * starMat z.1.2), z.1.2 * z.2.2))
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_times {g h : E → Ambient} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun z => times (g z) (h z)) :=
  times_smooth.comp (hg.prodMk hh)

theorem left_derivative (z : Ambient) {f : ℝ → Ambient} {x : Ambient} {t : ℝ}
    (hf : HasDerivAt f x t) :
    HasDerivAt (fun r => times z (f r)) (action z.2 x.1,z.2*x.2) t := by
  let k := pack.toContinuousLinearMap
  let u := unpack.toContinuousLinearMap
  have hk := k.hasFDerivAt.comp_hasDerivAt t hf.fst
  have hd : HasDerivAt (fun r => (f r).2) x.2 t := hf.snd
  have hl := ((hk.const_mul z.2).mul_const (starMat z.2))
  exact ((u.hasFDerivAt.comp_hasDerivAt t hl).const_add z.1).prodMk (hd.const_mul z.2)

def field (X z : Ambient) : Ambient := (action z.2 X.1,z.2*X.2)

def spinAction (A : Mat) (p : Four) := unpack (A * pack p + pack p * Aᴴ)

def cross (X Y : Ambient) : Ambient := (spinAction X.2 Y.1,X.2*Y.2)

theorem field_smooth (X : Ambient) : ContDiff ℝ ∞ (field X) := by
  let u := unpack.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun z : Ambient => (u (z.2 * pack X.1 * starMat z.2),z.2*X.2))
  fun_prop

theorem field_one (X : Ambient) : field X (point 1) = X := by
  rw [field, one, act_id, one_mul]

theorem field_derivative (X Y : Ambient) {f : ℝ → Ambient} (h : f 0 = point 1)
    (hf : HasDerivAt f X 0) : HasDerivAt (fun t => field Y (f t)) (cross X Y) 0 := by
  let u := unpack.toContinuousLinearMap
  have hd : HasDerivAt (fun r => (f r).2) X.2 0 := hf.snd
  have h₁ := hd.mul_const (pack Y.1)
  have h₂ := starMat.hasFDerivAt.comp_hasDerivAt 0 hf.snd
  have ha := u.hasFDerivAt.comp_hasDerivAt 0 (h₁.fun_mul h₂)
  refine (ha.prodMk (hd.mul_const Y.2)).congr_deriv ?_
  simp [h, one, starMat, u, cross, spinAction]
  rw [← map_add]
  rfl

end
end Theory.PoincareDomain
