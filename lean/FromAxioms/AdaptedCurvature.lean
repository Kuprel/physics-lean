import FromAxioms.Rays

/-!
# Curvature in the transported frame

Convert a null frame (k,l,e₁,e₂) to orthonormal axes in which k has
components (1,1,0,0). Both the tidal matrix and the Ricci contraction
then agree with the quantities in the metric chart.
-/

namespace FromAxioms.RayBundle
noncomputable section
open RayTransport Matrix Curvature Raychaudhuri Horizon
open LightSheets (Tensor RiemannSymmetries tidal contraction ray)

def adapted (F : Axes) : Axes :=
  ![(1 / 2 : ℝ) • F 0 + F 1, (1 / 2 : ℝ) • F 0 - F 1, F 2, F 3]

def components (F : Axes) (G : Mat) : Mat :=
  Matrix.of fun i j => pair G (adapted F i) (adapted F j)

theorem adapted_sum (F : Axes) : adapted F 0 + adapted F 1 = F 0 := by
  simp [adapted]
  module

theorem adapted_side (F : Axes) (a : Fin 2) : adapted F a.succ.succ = screen F a := by
  fin_cases a <;> rfl

theorem Calibrated.orthonormal {G : Mat} {F : Axes} (h : Calibrated G F) :
    components F G = eta := by
  have ha (x y z : Pt) : pair G (x+y) z = pair G x z + pair G y z := add_dotProduct _ _ _
  have hb (x y z : Pt) : pair G x (y+z) = pair G x y + pair G x z := by
    rw [pair, pair, pair, mulVec_add, dotProduct_add]
  have hc (c : ℝ) (x y : Pt) : pair G (c • x) y = c * pair G x y := smul_dotProduct _ _ _
  have hd (c : ℝ) (x y : Pt) : pair G x (c • y) = c * pair G x y := by
    rw [pair, pair, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have he (x y z : Pt) : pair G (x-y) z = pair G x z - pair G y z := sub_dotProduct _ _ _
  have hf (x y z : Pt) : pair G x (y-z) = pair G x y - pair G x z := by
    rw [pair, pair, pair, mulVec_sub, dotProduct_sub]
  unfold Calibrated at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [components, adapted, ha, hb, hc, hd, he, hf, h, eta] <;> norm_num

def curvatureComponents (F : Axes) (R : Tensor) : Tensor := fun a b c d =>
  ∑ i, ∑ k, adapted F a i * adapted F c k *
    ∑ j, ∑ l, R i j k l * adapted F b j * adapted F d l

private theorem exchange (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ k, ∑ j, ∑ l, f i k j l) = ∑ j, ∑ l, ∑ i, ∑ k, f i k j l := by
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]


theorem curvature_symmetries (F : Axes) {R : Tensor} (h : RiemannSymmetries R) :
    RiemannSymmetries (curvatureComponents F R) := by
  constructor
  · intro a b c d
    simp only [curvatureComponents, Finset.mul_sum, ← Finset.sum_neg_distrib]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [h.skew i j]
    ring
  · intro a b c d
    simp only [curvatureComponents, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.pair i j]
    ring

theorem adapted_tidal (F : Axes) (R : Tensor) :
    tidal (curvatureComponents F R) = screenTidal R (F 0) (screen F) := by
  ext a b
  simp only [tidal, of_apply, ray, quad_vec, mul_zero, zero_mul, one_mul, mul_one,
    add_zero, screenTidal, curvatureComponents, adapted_side, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [← mul_add, ← Finset.sum_add_distrib, tidalForm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have ha (m : Fin 4) : adapted F 0 m + adapted F 1 m = F 0 m :=
    congrFun (adapted_sum F) m
  rw [← ha j, ← ha l]
  ring


theorem components_eq (F : Axes) (G : Mat) :
    components F G = Matrix.of (adapted F) * G * (Matrix.of (adapted F))ᵀ := by
  ext i j
  rw [components, of_apply, pair, dotProduct_mulVec]
  rfl

theorem Calibrated.inverse_metric {G Q : Mat} {F : Axes} (h : Calibrated G F)
    (hi : G * Q = 1) : (Matrix.of (adapted F))ᵀ * eta * Matrix.of (adapted F) = Q := by
  let M := Matrix.of (adapted F)
  have hm : M * G * Mᵀ = eta := (components_eq F G).symm.trans h.orthonormal
  have hl : M * G * (Mᵀ * eta) = 1 := by
    rw [← Matrix.mul_assoc, hm, eta_mul_eta]
  have hr := mul_eq_one_comm.mp hl
  rw [← Matrix.mul_assoc] at hr
  exact calc
    Mᵀ * eta * M = Mᵀ * eta * M * (G * Q) := by rw [hi, mul_one]
    _ = Q := by rw [← Matrix.mul_assoc, hr, one_mul]

private theorem contract_axes {G Q : Mat} {F : Axes} (h : Calibrated G F) (hi : G * Q = 1)
    (R : Tensor) (b d : Fin 4) :
    contraction (curvatureComponents F R) b d =
      ∑ i, ∑ k, Q k i * ∑ j, ∑ l, R i j k l * adapted F b j * adapted F d l := by
  simp only [contraction, of_apply, curvatureComponents,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hq := congrFun (congrFun (h.inverse_metric hi) k) i
  simp only [Matrix.mul_apply, transpose_apply, of_apply, eta, Fin.sum_univ_four] at hq
  rw [← hq]
  simp
  ring


theorem adapted_ricci {g q : Field} {p : Pt} {F : Axes} (h : Calibrated (atPoint g p) F)
    (hi : g * q = 1) (Γ : Conn) :
    contraction (curvatureComponents F (rm g Γ p)) = components F (ric Γ p) := by
  have hr (j l : Fin 4) :
      ric Γ p j l = ∑ i, ∑ k, atPoint q p k i * rm g Γ p i j k l := by
    rw [ric, atPoint, Matrix.map_apply, ricci_eq_sum_lowered _ _ _ _ hi, Finset.sum_comm]
    simp only [rm, LightSheets.atEvent, atPoint, Matrix.map_apply, map_sum, map_mul]
  ext b d
  rw [contract_axes h (RayTransport.inverse hi p)]
  simp only [components, of_apply, pair, mulVec, dotProduct, hr,
    Finset.mul_sum, Finset.sum_mul]
  rw [exchange]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem adapted_einstein {g q : Field} {p : Pt} {F : Axes} (h : Calibrated (atPoint g p) F)
    (hi : g * q = 1) {Γ : Conn} {T : Mat} {C f : ℝ}
    (he : ric Γ p - C • T = f • atPoint g p) :
    contraction (curvatureComponents F (rm g Γ p)) - C • components F T = f • eta := by
  rw [adapted_ricci h hi, ← h.orthonormal, components_eq, components_eq, components_eq,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub, he,
    Matrix.mul_smul, Matrix.smul_mul]

theorem adapted_energy (F : Axes) (T : Mat) :
    quad (components F T) ray = quad T (F 0) := by
  have h : (Matrix.of (adapted F))ᵀ *ᵥ ray = F 0 := by
    funext i
    simpa [mulVec, dotProduct, Fin.sum_univ_four, ray] using congrFun (adapted_sum F) i
  rw [components_eq, quad, ← mulVec_mulVec, h, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, h]
  rfl

end
end FromAxioms.RayBundle
