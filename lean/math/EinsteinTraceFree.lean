import math.EinsteinTrace

/-!
# The trace-free equation and a single cosmological constant

No scalar field equation is assumed. The trace-free Ricci relation
determines one function. Conservation forces its corrected value to be
constant. On a connected smooth coordinate space this leaves exactly
one real number for each solution, with the converse as well.
-/
namespace Theory.EinsteinGeometry
noncomputable section
open Matrix Curvature FirstOrderAction
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}

namespace Patch
variable (P : Patch n A)

def TraceFreeEquation (κ : ℝ) (T : Mat n A) := P.traceFree (P.Ric - κ • T) = 0

theorem traceFree_form (κ : ℝ) (T : Mat n A) :
    P.TraceFreeEquation κ T ↔
    P.Ric - ((n : ℝ)⁻¹ • P.R) • P.g = κ • (T - ((n : ℝ)⁻¹ • P.tr T) • P.g) := by
  rw [TraceFreeEquation,traceFree,correct,tr_sub,tr_ric,tr_scale,smul_sub,
    sub_smul,smul_sub κ,← smul_assoc κ,smul_comm (n : ℝ)⁻¹ κ,
    sub_sub_sub_comm,sub_eq_zero]

theorem field_iff (b : A) (κ : ℝ) (T : Mat n A) :
    P.field b = κ • T ↔ P.Ric - κ • T = ((1/2 : ℝ) • P.R - b) • P.g := by
  rw [field,einstein_correction,correct,tr_ric,sub_smul]
  constructor <;> intro e
  · rw [← e]
    abel
  · have w := sub_eq_iff_eq_add.mp e
    rw [w]
    abel

/-- At first the missing trace is just an element of the coordinate
algebra. It is unique even without conservation. -/
theorem traceFree_field (hn : 0 < n) (κ : ℝ) (T : Mat n A) :
    P.TraceFreeEquation κ T ↔ ∃! b : A, P.field b = κ • T := by
  rw [TraceFreeEquation,traceFree_kernel _ hn]
  simp_rw [field_iff]
  constructor
  · rintro ⟨a,ha,u⟩
    refine ⟨(1/2 : ℝ) • P.R - a,by dsimp only; rw [sub_sub_cancel]; exact ha,fun b hb => ?_⟩
    rw [← u _ hb,sub_sub_cancel]
  · rintro ⟨b,hb,_⟩
    exact ⟨_,hb,fun c hc => P.metric_injective hn (hc.symm.trans hb)⟩

/-- No choice of a particular coefficient algebra is needed here. -/
theorem traceFree_integrated (hn : 0 < n) {κ : ℝ} (hk : κ ≠ 0) (T : Mat n A) :
    P.TraceFreeEquation κ T ∧ P.div T = 0 ↔
      ∃! b : A, (∀ d, P.δ d b = 0) ∧ P.field b = κ • T := by
  rw [P.traceFree_field hn]
  constructor
  · rintro ⟨⟨b,hb,u⟩,ht⟩
    exact ⟨b,⟨(P.constant_iff hk hb).mpr ht,hb⟩,fun _ h => u _ h.2⟩
  · rintro ⟨b,⟨hd,hb⟩,_⟩
    have ht := (P.constant_iff hk hb).mp hd
    refine ⟨⟨b,hb,fun a ha => ?_⟩,ht⟩
    exact P.metric_injective hn (add_left_cancel (ha.trans hb.symm))

theorem equation_value (Λ κ : ℝ) (T : Mat n A) :
    P.Equation Λ κ T ↔ P.field (algebraMap ℝ A Λ) = κ • T := by
  rw [Equation,field,IsScalarTower.algebraMap_smul]

theorem lambda_unique [Nontrivial A] (hn : 0 < n) {Λ Λ' κ : ℝ} {T : Mat n A}
    (h : P.Equation Λ κ T) (h' : P.Equation Λ' κ T) : Λ = Λ' := by
  have he := ((P.equation_value _ _ _).mp h).trans ((P.equation_value _ _ _).mp h').symm
  have hi := P.metric_injective hn (add_left_cancel he)
  exact (algebraMap ℝ A).injective hi

/-- Constant elements of a general differential algebra can be more
numerous than the real scalars. This hypothesis isolates that issue. -/
def RealConstants := ∀ b : A, (∀ d, P.δ d b = 0) → ∃ r : ℝ, b = algebraMap ℝ A r

theorem traceFree_equivalence [Nontrivial A] (hn : 0 < n) (conn : P.RealConstants)
    {κ : ℝ} (hk : κ ≠ 0) (T : Mat n A) :
    P.TraceFreeEquation κ T ∧ P.div T = 0 ↔ ∃! Λ : ℝ, P.Equation Λ κ T := by
  constructor
  · intro h
    obtain ⟨b,⟨hd,hb⟩,_⟩ := (P.traceFree_integrated hn hk T).mp h
    obtain ⟨r,rfl⟩ := conn b hd
    have e := (P.equation_value r κ T).mpr hb
    exact ⟨r,e,fun _ h' => P.lambda_unique hn h' e⟩
  · rintro ⟨r,e,_⟩
    have er := (P.equation_value r κ T).mp e
    refine ⟨(P.traceFree_field hn κ T).mpr ⟨_,er,fun a ha => ?_⟩,(P.source_conserved hk e).2⟩
    exact P.metric_injective hn (add_left_cancel (ha.trans er.symm))

end Patch

/-- All smooth functions on the coordinate space. The condition on
constants is proved for this algebra, not an input of this theorem. -/
theorem trace_free_einstein (hn : 0 < n) (g gi : Mat n (SmoothFn n))
    (hg : gᵀ = g) (hi : g * gi = 1) {κ : ℝ} (hk : κ ≠ 0) (T : Mat n (SmoothFn n)) :
    let P := smooth g gi hg hi
    P.TraceFreeEquation κ T ∧ P.div T = 0 ↔ ∃! Λ : ℝ, P.Equation Λ κ T :=
  (smooth g gi hg hi).traceFree_equivalence hn smooth_constant hk T

end
end Theory.EinsteinGeometry
