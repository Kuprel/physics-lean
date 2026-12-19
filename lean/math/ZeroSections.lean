import math.WeightedReachability

/-!
# Thin zero sections of a generating cone

A linear functional taking both signs on a cone cuts out a set spanning
its entire kernel. Consequently, if all normalized zeros fit in a
subspace of codimension at least two, the functional can be oriented
to be nonnegative on the cone. This applies without assuming the
functional was originally an allowed test.
-/
namespace Theory.ZeroSections
noncomputable section
open Set StateCount Apart Module

variable {B : System} {p : Dual ℝ B.Space} {D : Submodule ℝ B.Space}

theorem kernel_le (zeros : ∀ x ∈ B.cone, p x = 0 → x ∈ D)
    {x y : B.Space} (hx : x ∈ B.cone) (hy : y ∈ B.cone)
    (pos : 0 < p x) (neg : p y < 0) : LinearMap.ker p ≤ D := by
  have fills (r : ℝ) : ∃ z ∈ B.cone, p z = r := by
    rcases le_total 0 r with h|h
    · exact ⟨(r / p x) • x,B.scale hx _ (div_nonneg h pos.le),
        by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne']⟩
    · exact ⟨(r / p y) • y,B.scale hy _ (div_nonneg_of_nonpos h neg.le),
        by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ neg.ne]⟩
  intro v hv
  obtain ⟨a,ha,b,hb,e⟩ := B.difference v
  have h := LinearMap.mem_ker.mp hv
  rw [e,map_sub,sub_eq_zero] at h
  obtain ⟨z,hz,hp⟩ := fills (-p b)
  have left := zeros (a + z) (B.plus ha hz) (by rw [map_add,h,hp,add_neg_cancel])
  have right := zeros (b + z) (B.plus hb hz) (by rw [map_add,hp,add_neg_cancel])
  rw [e,← add_sub_add_right_eq_sub a b z]
  exact D.sub_mem left right

theorem oriented (w : Weight B) (thin : finrank ℝ D + 1 < B.count)
    (zeros : ∀ x ∈ base w, p x = 0 → x ∈ D) :
    ∃ q : Dual ℝ B.Space, (∀ x, q x = 0 ↔ p x = 0) ∧
      (∀ x ∈ B.cone, 0 ≤ q x) ∧ ∃ x ∈ base w, 0 < q x := by
  have impossible (le : LinearMap.ker p ≤ D) : False := by
    have h := p.finrank_range_add_finrank_ker
    have u := Submodule.finrank_mono le
    have a : finrank ℝ (LinearMap.range p) ≤ 1 := by
      simpa using (LinearMap.range p).finrank_le
    unfold System.count at thin
    omega
  have conezero (x) (hx : x ∈ B.cone) (hp : p x = 0) : x ∈ D := by
    by_cases h : x = 0
    · rw [h]; exact D.zero_mem
    obtain ⟨y,hy,e⟩ := normalize w hx h
    rw [e,map_smul,smul_eq_mul] at hp
    rw [e]
    exact D.smul_mem _ (zeros y hy ((mul_eq_zero.mp hp).resolve_left (w.pos _ hx h).ne'))
  obtain ⟨q,eq,nonneg⟩ : ∃ q : Dual ℝ B.Space,
      (∀ x, q x = 0 ↔ p x = 0) ∧ ∀ x ∈ B.cone, 0 ≤ q x := by
    by_cases h : ∀ x ∈ B.cone, 0 ≤ p x
    · exact ⟨p,fun _ => Iff.rfl,h⟩
    push Not at h
    obtain ⟨y,hy,neg⟩ := h
    refine ⟨-p,fun _ => by simp,fun x hx => neg_nonneg.mpr (le_of_not_gt fun pos => ?_)⟩
    exact impossible (kernel_le conezero hx hy pos neg)
  refine ⟨q,eq,nonneg,?_⟩
  by_contra! none
  have all : ⊤ ≤ D := by
    rw [← WeightedReachability.base_spans w]
    exact Submodule.span_le.mpr fun x hx =>
      zeros _ hx ((eq x).mp (le_antisymm (none x hx) (nonneg _ hx.1)))
  exact impossible (le_top.trans all)

end
end Theory.ZeroSections
