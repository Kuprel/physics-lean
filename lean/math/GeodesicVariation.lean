import math.Curvature

/-!
# Varying affinely parametrized geodesics

The first parameter is distance along a ray in affine units. The other two
label neighboring rays. Pull the connection back along a smooth family in
one chart. The mixed partials commute, but covariant derivatives have a
curvature term. This gives the Jacobi equation with the sign of `Curvature`.

A geodesic is defined by parallel velocity. Identifying a physical signal
with a null geodesic requires a propagation law.
-/
namespace Theory.GeodesicVariation
open Matrix Curvature Filter Topology
open scoped ContDiff
noncomputable section

abbrev Param := Fin 3 → ℝ
abbrev Scalar := ↥(SmoothFn 3)
abbrev Vec (n : ℕ) := Fin n → Scalar
abbrev Square (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A
abbrev ChartMatrix (n : ℕ) := Square n (SmoothFn n)

variable {n : ℕ}

def coords (X : Vec n) (u : Param) : Fin n → ℝ := fun a => (X a).val u

def pull (X : Vec n) : SmoothFn n →ₐ[ℝ] Scalar where
  toFun f := ⟨f.val ∘ coords X, (smooth_contDiff f).comp
    (contDiff_pi.mpr fun a => smooth_contDiff (X a))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

abbrev D := smoothD 3

def diff (i : Fin 3) (Y : Vec n) : Vec n := fun a => D i (Y a)

theorem diff_comm (i j : Fin 3) (X : Vec n) :
    diff i (diff j X) = diff j (diff i X) :=
  funext fun a => smoothD_commuting 3 i j (X a)

/-- The coordinate chain rule, including both transverse parameters. -/
theorem chain (X : Vec n) (i : Fin 3) (f : SmoothFn n) :
    D i (pull X f) = ∑ a, diff i X a * pull X (smoothD n a f) := by
  apply Subtype.ext
  funext u
  have hd : DifferentiableAt ℝ (coords X) u :=
    differentiableAt_pi.mpr fun a => smooth_differentiable (X a) u
  let v := fderiv ℝ (coords X) u (Pi.single i 1)
  have hv (a : Fin n) : v a = (diff i X a).val u := by
    unfold v coords
    rw [fderiv_pi (fun a => smooth_differentiable (X a) u)]
    rfl
  have hsum : v = ∑ a, v a • Pi.single a (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (f.val ∘ coords X) u (Pi.single i 1) = _
  rw [fderiv_comp u (smooth_differentiable f _) hd, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f.val (coords X u) v = _
  conv_lhs => rw [hsum, map_sum]
  change _ = (SmoothFn 3).val (∑ a, diff i X a * pull X (smoothD n a f)) u
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, smul_eq_mul, hv]
  rfl

variable (X : Vec n) (Γ : Fin n → ChartMatrix n)

/-- The connection matrix in parameter direction i. -/
def omega (i : Fin 3) : Square n Scalar :=
  ∑ a, diff i X a • (Γ a).map (pull X)

def nabla (i : Fin 3) (Y : Vec n) : Vec n :=
  diff i Y + omega X Γ i *ᵥ Y

theorem interchange (ht : TorsionFree Γ) (i j : Fin 3) :
    nabla X Γ i (diff j X) = nabla X Γ j (diff i X) := by
  unfold nabla
  rw [diff_comm i j]
  congr 1
  funext a
  simp only [omega, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply]
  simp only [smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [ht c a b]
  ring

theorem diff_mulVec (i : Fin 3) (M : Square n Scalar) (Y : Vec n) :
    diff i (M *ᵥ Y) = dMat (D i) M *ᵥ Y + M *ᵥ diff i Y := by
  funext a
  simp only [diff, mulVec, dotProduct, map_sum, Derivation.leibniz,
    smul_eq_mul, Pi.add_apply, dMat_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

def pulledCurvature (i j : Fin 3) : Square n Scalar :=
  dMat (D i) (omega X Γ j) - dMat (D j) (omega X Γ i) +
    omega X Γ i * omega X Γ j - omega X Γ j * omega X Γ i

theorem commutator (i j : Fin 3) (Y : Vec n) :
    nabla X Γ i (nabla X Γ j Y) - nabla X Γ j (nabla X Γ i Y) =
      pulledCurvature X Γ i j *ᵥ Y := by
  have ha (Z W : Vec n) (k : Fin 3) : diff k (Z + W) = diff k Z + diff k W :=
    funext fun _ => map_add _ _ _
  simp only [nabla, ha, diff_mulVec, mulVec_add, mulVec_mulVec, pulledCurvature,
    sub_mulVec, add_mulVec, diff_comm i j]
  abel

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- Differentiating a pulled back connection produces one mixed partial of
the family. It will cancel when the parameter directions are exchanged. -/
theorem derivative_omega (i j : Fin 3) :
    dMat (D i) (omega X Γ j) + omega X Γ i * omega X Γ j =
      (∑ d, diff i (diff j X) d • (Γ d).map (pull X)) +
        ∑ c, ∑ d, (diff i X c * diff j X d) •
          (dMat (smoothD n c) (Γ d) + Γ c * Γ d).map (pull X) := by
  have hD (d : Fin n) : dMat (D i) ((Γ d).map (pull X)) =
      ∑ c, diff i X c • (dMat (smoothD n c) (Γ d)).map (pull X) := by
    apply Matrix.ext
    intro a b
    simpa only [dMat_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using chain X i (Γ d a b)
  unfold omega
  simp only [dMat_sum, dMat_smul, hD, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [add_assoc]
  congr 1
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, smul_add]
  simp only [mul_comm (diff j X d)]

/-- Curvature of the pulled back connection is the pullback of the chart
curvature evaluated on the two parameter velocities. -/
theorem curvature_pull (i j : Fin 3) :
    pulledCurvature X Γ i j =
      ∑ c, ∑ d, (diff i X c * diff j X d) •
        (curvature (smoothD n) Γ c d).map (pull X) := by
  rw [show pulledCurvature X Γ i j =
      (dMat (D i) (omega X Γ j) + omega X Γ i * omega X Γ j) -
        (dMat (D j) (omega X Γ i) + omega X Γ j * omega X Γ i) by unfold pulledCurvature; abel,
    derivative_omega, derivative_omega, diff_comm i j, add_sub_add_left_eq_sub]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have he : curvature (smoothD n) Γ c d =
      (dMat (smoothD n c) (Γ d) + Γ c * Γ d) -
      (dMat (smoothD n d) (Γ c) + Γ d * Γ c) := by unfold curvature; abel
  rw [he, Matrix.map_sub _ (map_sub _), smul_sub, mul_comm (diff j X d)]

/-- Only a neighborhood of the event is needed. Neighboring rays may
leave the chart or form caustics later. -/
def GeodesicsAt (u : Param) : Prop :=
  ∀ᶠ w in 𝓝 u, ∀ a, (nabla X Γ 0 (diff 0 X) a).val w = 0

def atParam (u : Param) : Scalar →ₐ[ℝ] ℝ where
  toFun f := f.val u
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem nabla_zero (Y : Vec n) (u : Param) (i : Fin 3)
    (h : ∀ᶠ w in 𝓝 u, ∀ a, (Y a).val w = 0) (a : Fin n) :
    atParam u (nabla X Γ i Y a) = 0 := by
  have hz : (Y a).val =ᶠ[𝓝 u] fun _ => 0 := h.mono fun _ hw => hw a
  have hd : atParam u (diff i Y a) = 0 := by
    change fderiv ℝ (Y a).val u (Pi.single i 1) = 0
    rw [hz.fderiv_eq]
    simp
  have hv (b : Fin n) : atParam u (Y b) = 0 := h.self_of_nhds b
  simp [nabla, mulVec, dotProduct, hd, hv]

/-- The geodesic variation identity. Direction 0 is affine time. -/
theorem jacobi (ht : TorsionFree Γ) {u : Param} (h : GeodesicsAt X Γ u)
    (i : Fin 3) (a : Fin n) :
    atParam u (nabla X Γ 0 (nabla X Γ 0 (diff i X)) a) =
      -atParam u ((pulledCurvature X Γ i 0 *ᵥ diff 0 X) a) := by
  have H := congrArg (atParam u) (congrFun (commutator X Γ i 0 (diff 0 X)) a)
  rw [Pi.sub_apply, map_sub, nabla_zero X Γ _ u i h, zero_sub, ← interchange X Γ ht 0 i] at H
  exact neg_eq_iff_eq_neg.mp H

end
end Theory.GeodesicVariation
