import Mathlib
import math.Irreducible

/-!
# Comparing quantities measured only on part of a domain

Each comparison is between two labels for which the same trial is defined.
No extension of a calibration to invalid labels affects the result.
-/

namespace Theory.PartialReadings
open Set
noncomputable section

variable {I X : Type*} (valid : I → X → Prop) (value : I → X → ℝ)

abbrev Pair (valid : I → X → Prop) :=
  {p : I × I × X // valid p.1 p.2.2 ∧ valid p.2.1 p.2.2}

def read (b : Bool) (p : Pair valid) (_ : Unit) :=
  Real.sigmoid (value (if b then p.val.1 else p.val.2.1) p.val.2.2)

theorem binary (b : Bool) (p : Pair valid) :
    read valid value b p () ∈ Icc (0:ℝ) 1 :=
  ⟨Real.sigmoid_nonneg _,Real.sigmoid_le_one _⟩

def Agree : Prop :=
  ∀ i j x, valid i x → valid j x → value i x = value j x

theorem agree_iff :
    Agree valid value ↔ ∀ p, read valid value true p () = read valid value false p () := by
  refine ⟨fun h p => congrArg Real.sigmoid (h _ _ _ p.property.1 p.property.2),?_⟩
  intro h i j x hi hj
  exact Real.sigmoid_injective (h ⟨(i,j,x),hi,hj⟩)

/-- Equivalently, a single scale can report each common trial, even if
there are no valid labels for some other trial. -/
theorem common_iff : Agree valid value ↔
    ∃ r : X → ℝ, (∀ x, r x ∈ Icc (0:ℝ) 1) ∧ ∃ meter : ℝ → ℝ, Function.Injective meter ∧
      ∀ i x, valid i x → r x = meter (value i x) := by
  classical
  constructor
  · intro h
    let r := fun x => if hx : ∃ i, valid i x then value hx.choose x else 0
    refine ⟨Real.sigmoid ∘ r,fun _ => ⟨Real.sigmoid_nonneg _,Real.sigmoid_le_one _⟩,
      Real.sigmoid,Real.sigmoid_injective,?_⟩
    intro i x hi
    have hx : ∃ j, valid j x := ⟨i,hi⟩
    simp only [Function.comp_apply,r,dite_eq_left hx]
    exact congrArg Real.sigmoid (h _ _ x hx.choose_spec hi)
  · rintro ⟨r,_,meter,inj,cal⟩ i j x hi hj
    exact inj ((cal i x hi).symm.trans (cal j x hj))

/-- Additivity is needed only for nonnegative durations. -/
theorem constant_rate {f : ℝ → ℝ} (meas : Measurable f)
    (add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y)
    (t : ℝ) (ht : 0 ≤ t) : f t = f 1 * t := by
  let g := fun x => if 0 ≤ x then f x else -f (-x)
  have zero : f 0 = 0 := by simpa using (add 0 0 le_rfl le_rfl).symm
  have pos (x) (h : 0 ≤ x) : g x = f x := ite_eq_left h
  have neg (x) (h : x ≤ 0) : g x = -f (-x) := by
    rcases h.eq_or_lt with rfl|hx
    · simp [g,zero]
    exact ite_eq_right hx.not_ge
  have cross (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 0) : g (x+y) = g x + g y := by
    rw [pos _ hx,neg _ hy]
    rcases le_total 0 (x+y) with h|h
    · rw [pos _ h]
      have e := add (x+y) (-y) h (neg_nonneg.mpr hy)
      rw [add_neg_cancel_right] at e
      linarith
    · rw [neg _ h]
      have e := add (-(x+y)) x (neg_nonneg.mpr h) hx
      rw [show -(x+y)+x = -y by ring] at e
      linarith
  have law (x y) : g (x+y) = g x + g y := by
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · rw [pos _ (add_nonneg hx hy),pos _ hx,pos _ hy,add x y hx hy]
    · exact cross x y hx hy
    · rw [add_comm x y,add_comm (g x),cross _ _ hy hx]
    · rw [neg _ (add_nonpos hx hy),neg _ hx,neg _ hy,neg_add,
        add _ _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy),neg_add]
  let h : ℝ →+ ℝ := ⟨⟨g, (pos 0 le_rfl).trans zero⟩,law⟩
  have hm : Measurable h :=
    Measurable.ite measurableSet_Ici meas (meas.comp measurable_neg).neg
  let L := h.toRealLinearMap (MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable h hm)
  have eq : g (t • (1:ℝ)) = t • g 1 := L.map_smul t 1
  rwa [smul_eq_mul, mul_one, pos t ht, smul_eq_mul, pos 1 zero_le_one, mul_comm t] at eq

end
end Theory.PartialReadings
