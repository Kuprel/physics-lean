import FromAxioms.ScreenIndex

/-!
# A nonnegative null index form excludes earlier focal points

Test the index on continuous piecewise C¹ screen fields based on the
initial surface and vanishing at the final endpoint. A single corner
suffices. The convention for the initial shape operator is V(0).
-/
namespace FromAxioms.HorizonCuts
open Matrix Raychaudhuri Set
noncomputable section

def Segment (X D : ℝ → Transverse) (a b : ℝ) :=
  (∀ t ∈ Icc a b, HasDerivAt X (D t) t) ∧ ContinuousOn D (Icc a b)

def Minimizing (A : Screen) (K : ℝ → Screen) (L : ℝ) : Prop := ∀ s ∈ Ico (0:ℝ) L,
  ∀ X D Y E : ℝ → Transverse, Segment X D 0 s → Segment Y E s L → X s = Y s → Y L = 0 →
    0 ≤ (A *ᵥ X 0) ⬝ᵥ X 0 + (∫ t in (0:ℝ)..s, integrand (K t) (X t) (D t)) +
      ∫ t in s..L, integrand (K t) (Y t) (E t)

structure NormalRay where
  J : ℝ → Screen
  V : ℝ → Screen
  Y : ℝ → Screen
  Z : ℝ → Screen
  K : ℝ → Screen
  initial : J 0 = 1
  shape : (V 0).IsSymm
  fixed : Y 0 = 0
  impulse : Z 0 = 1

namespace NormalRay
structure RegularData (R : NormalRay) (t : ℝ) : Prop where
  normal : Deviation R.J R.V R.K t
  angular : Deviation R.Y R.Z R.K t
  symm : (R.K t).IsSymm
  cont : ContinuousAt R.K t

theorem symmetric (R : NormalRay) {s : ℝ} (hs : 0 ≤ s)
    (reg : ∀ t ∈ Icc 0 s, R.RegularData t) : (deformation R.J R.V s).IsSymm :=
  twist_free hs (fun t ht => (reg t ht).normal) (fun t ht => (reg t ht).symm)
    (by simpa [R.initial] using R.shape)

theorem no_focal (R : NormalRay) {L s : ℝ} (hs : s ∈ Ico 0 L)
    (reg : ∀ t ∈ Icc 0 s, R.RegularData t) (hmin : Minimizing (R.V 0) R.K L) :
    (R.J s).det ≠ 0 := by
  intro hf
  obtain ⟨w,hw,he⟩ := exists_mulVec_eq_zero_iff.mpr hf
  let v := R.V s *ᵥ w
  have hv : v ≠ 0 := phase_regular hs.1 (fun t ht => (reg t ht).normal)
    (fun t ht => (reg t ht).angular) (fun t ht => (reg t ht).symm)
    R.initial R.fixed R.impulse hw he
  have hn : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hv
  let Y (t : ℝ) := ((L-t)/(L-s)) • v
  let E (_ : ℝ) := ((0-1)/(L-s)) • v
  have hL : L-s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hsY : Segment Y E s L :=
    ⟨fun t _ => (((hasDerivAt_const t L).sub (hasDerivAt_id' t)).div_const (L-s)).smul_const v,
      continuousOn_const⟩
  let C := (R.V 0 *ᵥ v) ⬝ᵥ v - (∫ t in (0:ℝ)..s, (R.K t *ᵥ v) ⬝ᵥ v) +
      ∫ t in s..L, integrand (R.K t) (Y t) (E t)
  have h (b : ℝ) : 0 ≤ C + 2*b*(v ⬝ᵥ v) := by
    let X t := b • (R.J t *ᵥ w) + v
    let D t := b • (R.V t *ᵥ w)
    have hx : Segment X D 0 s := by
      constructor
      · intro t ht
        exact ((vector_diff (reg t ht).normal.velocity w).const_smul b).add_const v
      · intro t ht
        exact (((vector_diff (reg t ht).normal.law w).const_smul b).continuousAt).continuousWithinAt
    have hi := hmin s hs X D Y E hx hsY (by simp only [X,Y,he,smul_zero,zero_add,div_self hL,one_smul]) (by simp [Y])
    have e := green hs.1 (fun t ht => (reg t ht).normal) (fun t ht => (reg t ht).symm)
      (fun t ht => (reg t ht).cont) R.initial R.shape w v he b
    dsimp only [X,D] at hi
    rw [R.initial, one_mulVec,e] at hi
    unfold C
    rw [add_right_comm]
    exact hi
  have e : 2 * ((-C-1)/(2 * (v ⬝ᵥ v))) * (v ⬝ᵥ v) = -C-1 := by field_simp
  have bad := h ((-C-1)/(2 * (v ⬝ᵥ v)))
  rw [e] at bad
  linarith
end NormalRay
end
end FromAxioms.HorizonCuts
