import math.WeightedTables
import math.WeightedReachability

/-!
# Recovering homogeneous data from a normalized slice

A linear reading on a generating cone is fixed by its values on
the unit slice. Injectivity on that slice lifts to the whole cone
when the reading determines the weight. For a family of functionals
the weight itself can be one of the readings.
-/
namespace Theory.ConicReadings
open Set Apart StateCount
noncomputable section

variable {A : StateCount.System} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The origin is included even for an empty normalized slice.
The convex hull allows mixtures of a generating list. -/
def Generated (A : StateCount.System) (S : Set A.Space) (u : Module.Dual ℝ A.Space) : Prop :=
  A.cone = insert 0 (WeightedTables.cone (convexHull ℝ S)) ∧ ∀ x ∈ S, u x = 1

theorem unit_slice {S : Set A.Space} {u : Module.Dual ℝ A.Space}
    (g : Generated A S u) (c : Convex ℝ S) :
    (∀ x ∈ A.cone, x ≠ 0 → 0 < u x) ∧ S = {x ∈ A.cone | u x = 1} := by
  obtain ⟨eq,one⟩ := g
  rw [c.convexHull_eq] at eq
  constructor
  · intro x hx hn
    rw [eq] at hx
    exact WeightedTables.positive u one (hx.resolve_left hn) hn
  · ext x
    rw [eq]
    have h := WeightedTables.normalized (x := x) u one
    by_cases zero : x = 0
    · subst x
      simp [← h]
    · simpa [zero] using h.symm

theorem generated_base (w : Weight A) : Generated A (base w) w.total := by
  refine ⟨?_,fun _ hx => hx.2⟩
  rw [(base_convex w).convexHull_eq]
  ext x
  constructor
  · intro hx
    by_cases h : x = 0
    · exact Or.inl h
    obtain ⟨a,ha,eq⟩ := normalize w hx h
    exact Or.inr ⟨w.total x,(w.pos x hx h).le,a,ha,eq⟩
  · rintro (rfl|⟨r,hr,y,hy,rfl⟩)
    · exact A.zero
    · exact A.scale hy.1 r hr

theorem nonempty_iff (w : Weight A) : (base w).Nonempty ↔ Nontrivial A.Space := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,0,fun e => ?_⟩
    exact one_ne_zero (hx.2.symm.trans ((congrArg w.total e).trans (map_zero _)))
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : A.Space)
    obtain ⟨a,ha,b,hb,eq⟩ := A.difference x
    by_cases za : a = 0
    · have zb : b ≠ 0 := by rintro rfl; simp [za] at eq; exact hx eq
      obtain ⟨y,hy,_⟩ := normalize w hb zb
      exact ⟨y,hy⟩
    obtain ⟨y,hy,_⟩ := normalize w ha za
    exact ⟨y,hy⟩

/-- Equality after a linear map, together with equality of weights, suffices. -/
theorem recover (w : Weight A) (f : A.Space →ₗ[ℝ] V) (inj : InjOn f (base w))
    {x y : A.Space} (hx : x ∈ A.cone) (hy : y ∈ A.cone)
    (eq : w.total x = w.total y) (same : f x = f y) : x = y := by
  by_cases zx : x = 0
  · by_contra ne
    have zy : y ≠ 0 := fun e => ne (zx.trans e.symm)
    exact (w.pos y hy zy).ne' (eq.symm.trans (by rw [zx,map_zero]))
  by_cases zy : y = 0
  · exact ((w.pos x hx zx).ne' (eq.trans (by rw [zy,map_zero]))).elim
  obtain ⟨a,ha,ea⟩ := normalize w hx zx
  obtain ⟨b,hb,eb⟩ := normalize w hy zy
  rw [← eq] at eb
  rw [ea,eb,map_smul,map_smul] at same
  have ab := inj ha hb (smul_right_injective _ (w.pos x hx zx).ne' same)
  exact ea.trans (by rw [ab]; exact eb.symm)

theorem separates (w : Weight A) {E : Set (Module.Dual ℝ A.Space)} (unit : w.total ∈ E)
    (inj : ∀ x ∈ base w, ∀ y ∈ base w, (∀ e ∈ E, e x = e y) → x = y) :
    Separates (A := A) E := by
  let f : A.Space →ₗ[ℝ] (E → ℝ) := LinearMap.pi (fun e => e.val)
  have hi : InjOn f (base w) := by
    intro x hx y hy eq
    exact inj x hx y hy (fun e he => congrFun eq ⟨e,he⟩)
  intro x hx y hy eq
  exact recover w f hi hx hy (eq _ unit) (funext fun e => eq _ e.property)

theorem ext_of_separates {E : Set (Module.Dual ℝ A.Space)} (sep : Separates (A := A) E)
    {x y : A.Space} (eq : ∀ e ∈ E, e x = e y) : x = y := by
  obtain ⟨a,ha,b,hb,h⟩ := A.difference (x-y)
  have ab := sep a ha b hb fun e he => by
    apply sub_eq_zero.mp
    rw [← map_sub,← h,map_sub,eq e he,sub_self]
  rw [ab,sub_self] at h
  exact sub_eq_zero.mp h

theorem nonneg (w : Weight A) (f : Module.Dual ℝ A.Space)
    (h : ∀ x ∈ base w, 0 ≤ f x) {x : A.Space} (hx : x ∈ A.cone) : 0 ≤ f x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨a,ha,e⟩ := normalize w hx z
  rw [e,map_smul,smul_eq_mul]
  exact mul_nonneg (w.pos x hx z).le (h a ha)

/-- Division by a positive event weight cancels the weight of the input. -/
theorem condition (w : Weight A) (F : A.Space →ₗ[ℝ] V) (u : Module.Dual ℝ V)
    {S : Set V} {E : Set (Module.Dual ℝ V)}
    (h : ∀ a ∈ base w, 0 < u (F a) → ∃ b ∈ S, ∀ e ∈ E, e (F a) = u (F a) * e b)
    {x : A.Space} (hx : x ∈ A.cone) (pos : 0 < u (F x)) :
    ∃ b ∈ S, ∀ e ∈ E, e (F x) / u (F x) = e b := by
  have nx : x ≠ 0 := by rintro rfl; simp at pos
  obtain ⟨a,ha,eq⟩ := normalize w hx nx
  have hw := w.pos x hx nx
  rw [eq,map_smul,map_smul,smul_eq_mul] at pos
  obtain ⟨b,hb,hb'⟩ := h a ha (pos_of_mul_pos_right pos hw.le)
  refine ⟨b,hb,fun e he => ?_⟩
  rw [eq,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hb' e he]
  exact (div_eq_iff pos.ne').mpr (by ring)

end
end Theory.ConicReadings
