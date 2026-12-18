import math.MetricMotion

/-!
# Point stress balance on a smooth worldline

Pair the distributional identity ∇ₐTᵃᵇ = Fᵇₐ jᵃ with a covector supported
on a proper-time segment. For the monopole distributions T = m u ⊗ u δ_X,
j = q u δ_X this gives the integral of m uᵇ ∇ᵤφᵦ + q φᵦ Fᵇₐ uᵃ.
Use one covector component at a time with a quadratic tent vanishing at
the endpoints. This weak hypothesis involves no acceleration.
-/
namespace Theory.PointStress
noncomputable section
open GeodesicVariation Curvature MetricMotion Matrix RayScreens

variable {n : ℕ} (X : Vec n) (g gi F : ChartMatrix n) (m q : ℝ)

def raised := gi.map (pull X) *ᵥ (F.map (pull X) *ᵥ diff 0 X)
def correction := omega X (leviCivita (smoothD n) g gi) 0 *ᵥ diff 0 X

/-- Negative of the divergence tested against (s-a)(b-s) dxⁱ. -/
def stress (u : Param) (i : Fin n) (a b s : ℝ) :=
  m * ((a+b-2*s) * path u (diff 0 X i) s -
    weight a b s * path u (correction X g gi i) s)

/-- Only the externally applied field enters this term. -/
def transfer (u : Param) (i : Fin n) (a b s : ℝ) :=
  q * weight a b s * path u (raised X gi F i) s

def LocalBalance : Prop :=
  ∀ u i a b, a < b → (∫ s in a..b,
    stress X g gi m u i a b s + transfer X gi F q u i a b s) = 0

theorem component (h : LocalBalance X g gi F m q) (u : Param) (i : Fin n) (s : ℝ) :
    m * path u (diff 0 (diff 0 X) i) s =
      q * path u (raised X gi F i) s - m * path u (correction X g gi i) s := by
  let P := fun r => m * path u (diff 0 X i) r
  let Dp := fun r => m * path u (diff 0 (diff 0 X) i) r
  let Q := fun r => q * path u (raised X gi F i) r - m * path u (correction X g gi i) r
  have dp (r) : HasDerivAt P (Dp r) r := (path_derivative u _ r).const_mul _
  have cp : Continuous Dp := continuous_const.mul (path_continuous u _)
  have cq : Continuous Q := (continuous_const.mul (path_continuous u _)).sub
    (continuous_const.mul (path_continuous u _))
  refine euler dp cp cq ?_ s
  intro a b hab
  refine Eq.trans (intervalIntegral.integral_congr ?_) (h u i a b hab)
  intro r _
  unfold stress transfer P Q
  ring

/-- The strong equation follows by integration by parts and localization. -/
theorem lorentz (h : LocalBalance X g gi F m q) :
    m • nabla X (leviCivita (smoothD n) g gi) 0 (diff 0 X) =
      q • (gi.map (pull X) *ᵥ (F.map (pull X) *ᵥ diff 0 X)) := by
  funext i
  apply Subtype.ext
  funext u
  have e := component X g gi F m q h u i 0
  simp only [path,axis,Pi.single_zero,add_zero] at e
  change atParam u (m • (diff 0 (diff 0 X) i + correction X g gi i)) =
    atParam u (q • raised X gi F i)
  rw [map_smul, map_smul, map_add, smul_eq_mul, smul_eq_mul, mul_add, e, sub_add_cancel]

theorem orthogonal (h : LocalBalance X g gi F m q) (hi : g * gi = 1)
    (skew : Fᵀ = -F) :
    diff 0 X ⬝ᵥ (g.map (pull X) *ᵥ
      (m • nabla X (leviCivita (smoothD n) g gi) 0 (diff 0 X))) = 0 := by
  rw [lorentz X g gi F m q h, mulVec_smul, mulVec_mulVec, ← Matrix.map_mul, hi,
    Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, dotProduct_smul]
  let v := diff 0 X
  let A := F.map (pull X)
  have ha : Aᵀ = -A := by unfold A; rw [← transpose_map, skew, Matrix.map_neg _ (map_neg _)]
  have he : v ⬝ᵥ (A *ᵥ v) = -(v ⬝ᵥ (A *ᵥ v)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, ha, neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have hz : v ⬝ᵥ (A *ᵥ v) = 0 := by
    apply Subtype.ext
    funext u
    have e := congrArg (atParam u) he
    rw [map_neg] at e
    change atParam u _ = atParam u 0
    rw [map_zero]
    linarith
  rw [hz, smul_zero]

end
end Theory.PointStress
