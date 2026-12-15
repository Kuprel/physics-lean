import FromAxioms.GeodesicVariation
import FromAxioms.Raychaudhuri

/-!
# Geodesic deviation on a transported light screen (given-light-sheet-regularity)

A screen is represented by two unit vectors E and their metric duals P.
Parallel transport of a covector is the rule for differentiating its readings
on a vector. Sideways displacement is measured modulo the light direction.
-/
namespace FromAxioms.RayScreens
open GeodesicVariation Curvature Raychaudhuri Matrix Filter Topology
noncomputable section

abbrev Event := Fin 4 → ℝ
abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ
abbrev Frame := Fin 2 → Vec 4
abbrev Connection := Fin 4 → ChartMatrix 4

/-- Follow the central ray of the family. -/
def axis (s : ℝ) : Param := Pi.single 0 s

theorem derivative (f : Scalar) (t : ℝ) :
    HasDerivAt (fun s => atParam (axis s) f) (atParam (axis t) (D 0 f)) t := by
  have h : HasDerivAt axis (Pi.single 0 1) t := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [axis] using hasDerivAt_id' t
    · simpa [axis, Pi.single_apply, hi] using hasDerivAt_const t (0 : ℝ)
  exact (smooth_differentiable f (axis t)).hasFDerivAt.comp_hasDerivAt t h

variable (X : Vec 4) (Γ : Connection) (P E : Frame)

/-- The separation of neighboring rays projected onto the screen. -/
def read (P : Frame) (Y : Fin 2 → Vec 4) (s : ℝ) : Screen :=
  Matrix.of fun a b => atParam (axis s) (P a ⬝ᵥ Y b)

def separation (X : Vec 4) (b : Fin 2) := diff b.succ X
def J (s : ℝ) := read P (separation X) s
def V (s : ℝ) := read P (fun b => nabla X Γ 0 (separation X b)) s

/-- Parallel transport of the two dual covectors on the central ray. -/
def Transport (t : ℝ) : Prop :=
  ∀ a i, atParam (axis t) (diff 0 (P a) i) =
    atParam (axis t) ((P a ᵥ* omega X Γ 0) i)

theorem read_derivative (Y : Fin 2 → Vec 4) {t : ℝ} (h : Transport X Γ P t) :
    HasDerivAt (read P Y) (read P (fun b => nabla X Γ 0 (Y b)) t) t := by
  refine (hasDerivAt_matrix_iff _ _ _).mpr fun a b => ?_
  have hp : D 0 (P a ⬝ᵥ Y b) =
      diff 0 (P a) ⬝ᵥ Y b + P a ⬝ᵥ diff 0 (Y b) := by
    simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, diff]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hd := derivative (P a ⬝ᵥ Y b) t
  rw [hp, map_add] at hd
  have he : atParam (axis t) (diff 0 (P a) ⬝ᵥ Y b) =
      atParam (axis t) ((P a ᵥ* omega X Γ 0) ⬝ᵥ Y b) := by
    simp only [dotProduct, map_sum, map_mul, h a]
  rw [he, add_comm] at hd
  simp only [read, of_apply, nabla, dotProduct_add, dotProduct_mulVec, map_add]
  exact hd

/-- The Riemann tensor lowered using the metric of the chart. -/
def Rm (g : ChartMatrix 4) (t : ℝ) (a b c d : Fin 4) : ℝ :=
  atParam (axis t) (pull X ((g * curvature (smoothD 4) Γ c d) a b))

def k (X : Vec 4) (t : ℝ) := coords (diff 0 X) (axis t)
def e (E : Frame) (t : ℝ) (a : Fin 2) := coords (E a) (axis t)

theorem skew (g : ChartMatrix 4) (t : ℝ) (a b c d : Fin 4) :
    Rm X Γ g t a b d c = -Rm X Γ g t a b c d := by
  unfold Rm
  rw [curvature_antisymm _ _ d c, Matrix.mul_neg, Matrix.neg_apply, map_neg, map_neg]

/-- A metric reading and the transverse decomposition at the point.
A separation can have an arbitrary component in the ray direction. -/
structure ScreenAt (g : ChartMatrix 4) (t : ℝ) : Prop where
  dual : ∀ a, P a = E a ᵥ* g.map (pull X)
  transport : Transport X Γ P t
  transverse : ∀ b, ∃ z : ℝ, coords (separation X b) (axis t) =
    (∑ a, J X P t a b • e E t a) + z • k X t

theorem projection (g : ChartMatrix 4) (t : ℝ) (a : Fin 2) (i : Fin 3)
    (hd : P a = E a ᵥ* g.map (pull X)) :
    atParam (axis t) (P a ⬝ᵥ (pulledCurvature X Γ i 0 *ᵥ diff 0 X)) =
      tidalPair (Rm X Γ g t) (k X t) (e E t a) (coords (diff i X) (axis t)) := by
  rw [hd, ← dotProduct_mulVec, curvature_pull]
  simp only [sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, mulVec_mulVec, ← Matrix.map_mul]
  simp only [dotProduct, mulVec, Matrix.map_apply, map_sum, map_mul, tidalPair, tidalForm,
    Finset.mul_sum]
  conv_lhs =>
    arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun d _ => ?_
  unfold e k coords Rm
  change (atParam (axis t) (diff i X c) * atParam (axis t) (diff 0 X d)) *
    (atParam (axis t) (E a μ) * (_ * atParam (axis t) (diff 0 X ν))) =
    atParam (axis t) (E a μ) * atParam (axis t) (diff i X c) *
      (_ * atParam (axis t) (diff 0 X ν) * atParam (axis t) (diff 0 X d))
  ring

theorem sideways (g : ChartMatrix 4) {t : ℝ} (h : ScreenAt X Γ P E g t) (a b : Fin 2) :
    tidalPair (Rm X Γ g t) (k X t) (e E t a) (coords (separation X b) (axis t)) =
      (screenTidal (Rm X Γ g t) (k X t) (e E t) * J X P t) a b := by
  obtain ⟨z, hz⟩ := h.transverse b
  rw [hz]
  have h0 := tidalPair_right _ (skew X Γ g t) (k X t) (e E t a)
  simp only [tidalPair, screenTidal, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
  conv_rhs => rw [← add_zero (_ + _), ← mul_zero z, ← h0]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => ?_
  ring

def K (g : ChartMatrix 4) (t : ℝ) := screenTidal (Rm X Γ g t) (k X t) (e E t)

/-- The actual matrix equation used in the focusing argument, obtained
from a family of geodesics. No condition on the second derivative of the
separation is assumed. -/
theorem deviation (g : ChartMatrix 4) (ht : TorsionFree Γ) {t : ℝ}
    (rays : GeodesicsAt X Γ (axis t)) (h : ScreenAt X Γ P E g t) :
    Deviation (J X P) (V X Γ P) (K X Γ E g) t := by
  refine ⟨read_derivative X Γ P _ h.transport, ?_⟩
  have hs := read_derivative X Γ P (fun b => nabla X Γ 0 (separation X b)) h.transport
  have hl : read P (fun b => nabla X Γ 0 (nabla X Γ 0 (separation X b))) t =
      -(K X Γ E g t * J X P t) := by
    ext a b
    rw [Matrix.neg_apply, K, ← sideways X Γ P E g h a b, separation,
      ← projection X Γ P E g t a b.succ (h.dual a)]
    simp only [read, of_apply, separation, dotProduct, map_sum, map_mul, jacobi X Γ ht rays,
      mul_neg, Finset.sum_neg_distrib]
  rw [hl] at hs
  exact hs

/-- Specialize to the connection computed from the metric, then use the
existing Raychaudhuri proof. -/
theorem focusing_from_family (g gi : ChartMatrix 4) (hg : gᵀ = g)
    (rays : GeodesicsAt X (leviCivita (smoothD 4) g gi) (axis 0))
    (h : ScreenAt X (leviCivita (smoothD 4) g gi) P E g 0)
    (hdet : (J X P 0).det ≠ 0)
    (hpar : deformation (J X P) (V X (leviCivita (smoothD 4) g gi) P) 0 = 0) :
    HasDerivAt (expansion (J X P) (V X (leviCivita (smoothD 4) g gi) P))
      (-(K X (leviCivita (smoothD 4) g gi) E g 0).trace) 0 :=
  focusing _ _ _ (deviation X _ P E g (leviCivita_torsion_free _ _ _ hg) rays h) hdet hpar

end
end FromAxioms.RayScreens
