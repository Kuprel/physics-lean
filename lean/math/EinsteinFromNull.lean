import math.EinsteinNullFrames

/-!
# Recovering the full equation from finitely many directions per point

Tests on Ricci determine the missing scalar by a trace. Commuting
derivatives and conservation then give one integration constant. Frame
choices can vary arbitrarily from point to point. The final theorem
uses actual smooth coordinates, with no separation or connectedness
postulate on an abstract algebra.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction Null

namespace Patch
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
variable (P : Patch (n+1) A)

theorem trace_value (x : A →ₐ[ℝ] ℝ) {T : Mat (n+1) A} {b : ℝ}
    (e : x.mapMatrix T = b • x.mapMatrix P.g) :
    x (((n+1 : ℕ) : ℝ)⁻¹ • P.tr T) = b := by
  have h : x.mapMatrix P.inv * x.mapMatrix P.g = 1 := by
    rw [← map_mul,mul_eq_one_comm.mp P.right,map_one]
  rw [map_smul,tr,AddMonoidHom.map_trace,← AlgHom.mapMatrix_apply,map_mul,e,
    Matrix.mul_smul,h,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,smul_eq_mul,
    mul_comm b,inv_mul_cancel_left₀ (by positivity)]

theorem sample_kernel {X : Type*} (ev : X → A →ₐ[ℝ] ℝ)
    (sep : ∀ a b : A, (∀ x, ev x a = ev x b) → a = b)
    {E : X → Form n} (fr : ∀ x, Frame ((ev x).mapMatrix P.g) (E x))
    {T : Mat (n+1) A} (hs : T.IsSymm) :
    (∀ x, sample (directions (E x)) ((ev x).mapMatrix T) = 0) ↔ P.traceFree T = 0 := by
  have ker (x : X) := (fr x).kernel (T := (ev x).mapMatrix T) (hs.map (ev x))
  simp_rw [ker]
  rw [traceFree_kernel P (Nat.succ_pos n)]
  constructor
  · intro h
    let b := ((n+1 : ℕ) : ℝ)⁻¹ • P.tr T
    have e : T = b • P.g := by
      ext i j
      apply sep
      intro x
      obtain ⟨u,hu⟩ := h x
      have he : ev x b = u := P.trace_value (ev x) hu
      rw [Matrix.smul_apply,smul_eq_mul,map_mul,he]
      exact congrArg (fun M => M i j) hu
    exact ⟨b,e,fun _ h => P.metric_injective (Nat.succ_pos _) (h.symm.trans e)⟩
  · rintro ⟨b,rfl,_⟩ x
    refine ⟨ev x b,?_⟩
    ext i j
    simp [AlgHom.mapMatrix_apply]

/-- The field relation seen through scalar contractions only. -/
def NullTests {X : Type*} (ev : X → A →ₐ[ℝ] ℝ) (E : X → Form n)
    (κ : ℝ) (T : Mat (n+1) A) : Prop :=
  ∀ x, sample (directions (E x)) ((ev x).mapMatrix P.Ric) =
    κ • sample (directions (E x)) ((ev x).mapMatrix T)

theorem null_iff {X : Type*} (ev : X → A →ₐ[ℝ] ℝ)
    (sep : ∀ a b : A, (∀ x, ev x a = ev x b) → a = b)
    {E : X → Form n} (fr : ∀ x, Frame ((ev x).mapMatrix P.g) (E x))
    (κ : ℝ) {T : Mat (n+1) A} (hs : T.IsSymm) :
    P.NullTests ev E κ T ↔ P.TraceFreeEquation κ T := by
  have hr : P.Ric.IsSymm := P.ric_symmetric
  rw [TraceFreeEquation,← sample_kernel P ev sep fr (hr.sub (hs.smul κ))]
  simp only [NullTests,map_sub,map_smul,sub_eq_zero]

end Patch

variable {n : ℕ}

def point (x : Fin n → ℝ) : SmoothFn n →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ _ x).comp (SmoothFn n).val

theorem point_separates (a b : SmoothFn n) (h : ∀ x, point x a = point x b) : a = b :=
  Subtype.ext (funext h)

/-- In dimension four the finite set consists of nine null rays per
point. The coupling is fixed but no cosmological value is supplied. -/
theorem einstein_from_null {g gi : Mat (n+1) (SmoothFn (n+1))}
    (hg : gᵀ = g) (hi : g * gi = 1)
    {E : Vec n → Form n} (fr : ∀ x, Frame ((point x).mapMatrix g) (E x))
    {κ : ℝ} (hk : κ ≠ 0) {T : Mat (n+1) (SmoothFn (n+1))} (hs : T.IsSymm) :
    let P := smooth g gi hg hi
    P.NullTests point E κ T ∧ P.div T = 0 ↔ ∃! Λ : ℝ, P.Equation Λ κ T :=
  (and_congr_left' (Patch.null_iff (smooth g gi hg hi) point point_separates
    (E := E) fr κ hs)).trans (trace_free_einstein (Nat.succ_pos n) g gi hg hi hk T)

end
end Theory.EinsteinGeometry
