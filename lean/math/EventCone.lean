import math.EventGaussianRank

/-!
# A canonical quadratic space without coordinates

An arbitrary balanced table, even of infinite rank, supplies its own
linear space. Its columns are null vectors for a nondegenerate symmetric
bilinear form. Their squared separations are the table entries. This
construction precedes any regularity assumption or choice of basis.
-/

namespace Theory.EventGeometry.Cone
noncomputable section
open Set Module

variable {E : Type*} {D : Table E}

def point (D : Table E) (x : E) : profiles D := ⟨column D x,column_mem D x⟩

theorem spans (D : Table E) : Submodule.span ℝ (range (point D)) = ⊤ := by
  apply Submodule.map_injective_of_injective (profiles D).subtype_injective
  rw [Submodule.map_span,Submodule.map_subtype_top,← range_comp]
  rfl

theorem eq_iff (b : Balanced D) (x y : E) :
    point D x = point D y ↔ observe D x = observe D y := by
  rw [Subtype.ext_iff,observe_eq,funext_iff]
  exact forall_congr' fun a => by
    change D a x = D a y ↔ _
    rw [b.symm a x,b.symm a y]

variable (b : Balanced D)

include b in
theorem represent (f : profiles D) : ∃ l : Dual ℝ (profiles D), ∀ y, l (point D y) = -f.val y / 2 := by
  obtain ⟨f,h⟩ := f
  change ∃ l : Dual ℝ (profiles D), ∀ y, l (point D y) = -f y / 2
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨x,rfl⟩ := h
    refine ⟨(-1/2 : ℝ) • ((LinearMap.proj x).comp (profiles D).subtype),fun y => ?_⟩
    change (-1/2 : ℝ) * D x y = -D y x / 2
    rw [b.symm]; ring
  | zero => exact ⟨0,fun y => by simp⟩
  | add x y _ _ a c =>
    obtain ⟨l,hl⟩ := a
    obtain ⟨k,hk⟩ := c
    exact ⟨l+k,fun w => by simp only [LinearMap.add_apply,hl,hk,Pi.add_apply]; ring⟩
  | smul r x _ a =>
    obtain ⟨l,hl⟩ := a
    exact ⟨r • l,fun w => by simp only [LinearMap.smul_apply,hl,Pi.smul_apply,smul_eq_mul]; ring⟩

def form : LinearMap.BilinForm ℝ (profiles D) where
  toFun f := (represent b f).choose
  map_add' f g := by
    apply LinearMap.ext_on_range (spans D)
    intro y
    rw [LinearMap.add_apply,(represent b _).choose_spec,(represent b _).choose_spec,
      (represent b _).choose_spec]
    change -(f.val y + g.val y)/2 = _
    ring
  map_smul' a f := by
    apply LinearMap.ext_on_range (spans D)
    intro y
    rw [RingHom.id_apply,LinearMap.smul_apply,(represent b _).choose_spec,
      (represent b _).choose_spec,smul_eq_mul]
    change -(a * f.val y)/2 = _
    ring

theorem apply_point (f : profiles D) (y : E) : form b f (point D y) = -f.val y / 2 :=
  (represent b f).choose_spec y

theorem gram (x y : E) : form b (point D x) (point D y) = -D x y / 2 := by
  rw [apply_point]
  change -D y x / 2 = _
  rw [b.symm]

theorem symm : (form b).IsSymm := by
  have e : form b = (form b).flip := by
    apply LinearMap.ext_on_range (spans D)
    intro x
    apply LinearMap.ext_on_range (spans D)
    intro y
    change _ = form b (point D y) (point D x)
    rw [gram,gram,b.symm]
  exact ⟨fun x y => DFunLike.congr_fun (DFunLike.congr_fun e x) y⟩

theorem nondegenerate : (form b).Nondegenerate := by
  have l : (form b).SeparatingLeft := by
    intro f h
    apply Subtype.ext
    funext y
    have a := h (point D y)
    rw [apply_point] at a
    change f.val y = 0
    linarith
  exact ⟨l,fun g h => l g (fun f => ((symm b).eq _ _).trans (h f))⟩

theorem null (x : E) : form b (point D x) (point D x) = 0 := by
  rw [gram,b.zero,neg_zero,zero_div]

theorem separation (x y : E) :
    form b (point D x - point D y) (point D x - point D y) = D x y := by
  simp only [map_sub,LinearMap.sub_apply,gram,b.zero,b.symm y x]
  ring

end
end Theory.EventGeometry.Cone
