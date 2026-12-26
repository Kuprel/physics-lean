import Mathlib
import math.Irreducible

/-!
# Step 1: a classical bit cannot flip smoothly

The state space of a system is a convex set. Its pure states are the extreme points:
the states that are not a mixture of two other states. A reversible change is an
invertible affine map (a map that respects mixtures) sending the state space onto itself.

This file checks the three claims of Step 1 of the page.

* `reversible_maps_pure_to_pure`: reversible changes send pure states to pure states.
* `classical_bit_reversible`, `classical_bit_cannot_flip_smoothly`: the classical bit,
  whose state space is the segment `[0, 1]`, has only two reversible changes, and no
  continuous family of them leads from "do nothing" to "flip".
* `ball_can_flip_smoothly`, `orthogonal_maps_ball`, `ball_flips_smoothly`: a ball does allow
  a smooth flip. Rotations do it, and each rotation maps the ball and its surface onto
  themselves.
-/

namespace Theory.Reversible

open Set Matrix

section Pure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One half of `reversible_maps_pure_to_pure`. A reversible change never turns a pure
state into a mixed one. If it did, running it backwards would write the pure state as a
mixture of two other states. -/
lemma image_extremePoints_subset (S : Set V) (T : V ≃ᵃ[ℝ] V) (hT : T '' S = S) :
    T '' (S.extremePoints ℝ) ⊆ S.extremePoints ℝ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_extremePoints] at hx ⊢
  obtain ⟨hxS, hext⟩ := hx
  have hsymm : ∀ y ∈ S, T.symm y ∈ S := by
    intro y hy
    rw [← hT] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    simpa using hs
  refine ⟨by rw [← hT]; exact mem_image_of_mem T hxS, ?_⟩
  intro y₁ hy₁ y₂ hy₂ hseg
  -- run the change backwards: `x` lies between `T⁻¹ y₁` and `T⁻¹ y₂`
  have hx' : x ∈ openSegment ℝ (T.symm y₁) (T.symm y₂) := by
    obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have h := Convex.combo_affine_apply (f := (T.symm : V →ᵃ[ℝ] V)) (x := y₁) (y := y₂) hab
    have h' : T.symm (a • y₁ + b • y₂) = a • T.symm y₁ + b • T.symm y₂ := h
    rw [← h', hxy]
    simp
  obtain ⟨h1, h2⟩ := hext _ (hsymm y₁ hy₁) _ (hsymm y₂ hy₂) hx'
  constructor
  · rw [← h1]; simp
  · rw [← h2]; simp

/-- **Step 1, first claim.** Reversible changes send pure states to pure states, and every
pure state is reached. In symbols: an invertible affine map that sends the state space `S`
onto itself sends the set of extreme points of `S` onto itself. -/
theorem reversible_maps_pure_to_pure (S : Set V) (T : V ≃ᵃ[ℝ] V) (hT : T '' S = S) :
    T '' (S.extremePoints ℝ) = S.extremePoints ℝ := by
  refine Subset.antisymm (image_extremePoints_subset S T hT) ?_
  intro y hy
  have hT' : T.symm '' S = S := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [← hT] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      simpa using hu
    · intro hz
      exact ⟨T z, by rw [← hT]; exact mem_image_of_mem T hz, by simp⟩
  have hy' := image_extremePoints_subset S T.symm hT' (mem_image_of_mem T.symm hy)
  exact ⟨T.symm y, hy', by simp⟩

end Pure

/-- The classical bit has exactly two pure states: certainly 0 and certainly 1. Its state
space is the segment `[0, 1]`, where the number is the chance of reading 1. -/
theorem classical_bit_pure_states : (Icc (0:ℝ) 1).extremePoints ℝ = {0, 1} :=
  Set.extremePoints_Icc zero_le_one

/-- The classical bit has only two reversible changes: do nothing, or flip. -/
theorem classical_bit_reversible (T : ℝ ≃ᵃ[ℝ] ℝ) (hT : T '' Icc 0 1 = Icc 0 1) :
    (∀ x, T x = x) ∨ (∀ x, T x = 1 - x) := by
  have hpure := reversible_maps_pure_to_pure (Icc (0:ℝ) 1) T hT
  rw [classical_bit_pure_states] at hpure
  -- `T` is a straight line through its values at 0 and 1
  have hline : ∀ x : ℝ, T x = (1 - x) * T 0 + x * T 1 := by
    intro x
    have h := T.apply_lineMap 0 1 x
    rw [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring] at h
    have hx : (1 - x) * 0 + x * 1 = x := by ring
    rw [hx] at h
    exact h
  have h0 : T 0 ∈ ({0, 1} : Set ℝ) := by
    rw [← hpure]; exact mem_image_of_mem T (by simp)
  have h1 : T 1 ∈ ({0, 1} : Set ℝ) := by
    rw [← hpure]; exact mem_image_of_mem T (by simp)
  simp only [mem_insert_iff, mem_singleton_iff] at h0 h1
  have hne : T 0 ≠ T 1 := fun h => zero_ne_one (T.injective h)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left; intro x; rw [hline, h0, h1]; ring
  · right; intro x; rw [hline, h0, h1]; ring
  · exact absurd (h0.trans h1.symm) hne

/-- **Step 1, main claim.** A classical bit cannot flip smoothly. Take any family of
reversible changes of the bit, one for each time `t`. Suppose the state "certainly 0" moves
continuously and the family starts by doing nothing to it. Then every member of the family
does nothing at all. In particular the flip is never reached. -/
theorem classical_bit_cannot_flip_smoothly (γ : ℝ → (ℝ ≃ᵃ[ℝ] ℝ))
    (hγ : ∀ t, γ t '' Icc 0 1 = Icc 0 1) (hcont : Continuous fun t => γ t 0)
    (h0 : γ 0 0 = 0) : ∀ t x, γ t x = x := by
  -- the state "certainly 0" is always sent to 0 or to 1
  have hval : ∀ t, γ t 0 = 0 ∨ γ t 0 = 1 := by
    intro t
    rcases classical_bit_reversible (γ t) (hγ t) with h | h
    · left; exact h 0
    · right; rw [h 0]; norm_num
  -- a continuous path cannot jump from 0 to 1 without passing 1/2
  have hzero : ∀ t, γ t 0 = 0 := by
    intro t
    rcases hval t with h | h
    · exact h
    · exfalso
      have hsub := intermediate_value_uIcc (f := fun s => γ s 0) (a := 0) (b := t)
        hcont.continuousOn
      have hmem : (1 / 2 : ℝ) ∈ uIcc (γ 0 0) (γ t 0) := by
        rw [h0, h, uIcc_of_le zero_le_one]
        exact mem_Icc.2 ⟨by norm_num, by norm_num⟩
      obtain ⟨s, -, hs⟩ := hsub hmem
      have hs' : γ s 0 = 1 / 2 := hs
      rcases hval s with h' | h'
      · rw [h'] at hs'; norm_num at hs'
      · rw [h'] at hs'; norm_num at hs'
  intro t x
  rcases classical_bit_reversible (γ t) (hγ t) with h | h
  · exact h x
  · exfalso
    have h' := h 0
    rw [hzero t] at h'
    norm_num at h'

/-- **Step 1, contrast.** A ball does allow a smooth flip. There is a continuous family of
`3 × 3` matrices `R t` with `(R t)ᵀ R t = 1`, so each keeps lengths, that starts at "do
nothing" and at `t = π` takes the north pole to the south pole. That each such matrix maps
the ball onto itself and the surface, the pure states, onto the surface is
`orthogonal_maps_ball` below, and `ball_flips_smoothly` joins the two. -/
theorem ball_can_flip_smoothly :
    ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ t, (R t)ᵀ * R t = 1) ∧ (∀ i j, Continuous fun t => R t i j) ∧ R 0 = 1 ∧
        (R Real.pi).mulVec ![0, 0, 1] = ![0, 0, -1] := by
  refine ⟨fun t => !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t],
    ?_, ?_, ?_, ?_⟩
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- A matrix with `Rᵀ R = 1` keeps the dot product of a vector with itself. -/
theorem orthogonal_keeps_length {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : Rᵀ * R = 1)
    (v : Fin n → ℝ) : R.mulVec v ⬝ᵥ R.mulVec v = v ⬝ᵥ v :=
  calc R.mulVec v ⬝ᵥ R.mulVec v = Matrix.vecMul v Rᵀ ⬝ᵥ R.mulVec v := by
        rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ Rᵀ.mulVec (R.mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- **A rotation keeps the ball and its surface.** A matrix with `Rᵀ R = 1` maps the solid
unit ball `v ⬝ v ≤ 1` onto itself, and the unit sphere `v ⬝ v = 1`, the pure states, onto
itself. Onto, because `R Rᵀ = 1` too, so `Rᵀ` undoes `R`. -/
theorem orthogonal_maps_ball {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : Rᵀ * R = 1) :
    R.mulVec '' {v | v ⬝ᵥ v ≤ 1} = {v | v ⬝ᵥ v ≤ 1} ∧
      R.mulVec '' {v | v ⬝ᵥ v = 1} = {v | v ⬝ᵥ v = 1} := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hRt : (Rᵀ)ᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hR'
  have back (w : Fin n → ℝ) : R.mulVec (Rᵀ.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
  constructor <;> ext w <;> constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [Set.mem_ofPred_eq, orthogonal_keeps_length R hR] using hv
  · intro hw
    refine ⟨Rᵀ.mulVec w, ?_, back w⟩
    simpa only [Set.mem_ofPred_eq, orthogonal_keeps_length Rᵀ hRt] using hw
  · rintro ⟨v, hv, rfl⟩
    simpa only [Set.mem_ofPred_eq, orthogonal_keeps_length R hR] using hv
  · intro hw
    refine ⟨Rᵀ.mulVec w, ?_, back w⟩
    simpa only [Set.mem_ofPred_eq, orthogonal_keeps_length Rᵀ hRt] using hw

/-- **Step 1, contrast, in full.** There is a continuous family of `3 × 3` matrices, starting
at "do nothing", each of which maps the solid unit ball onto itself and its surface onto
itself, and which at `t = π` takes the north pole to the south pole. -/
theorem ball_flips_smoothly :
    ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ t, (R t).mulVec '' {v | v ⬝ᵥ v ≤ 1} = {v | v ⬝ᵥ v ≤ 1}) ∧
      (∀ t, (R t).mulVec '' {v | v ⬝ᵥ v = 1} = {v | v ⬝ᵥ v = 1}) ∧
      (∀ i j, Continuous fun t => R t i j) ∧ R 0 = 1 ∧
        (R Real.pi).mulVec ![0, 0, 1] = ![0, 0, -1] := by
  obtain ⟨R, hR, hc, h0, hπ⟩ := ball_can_flip_smoothly
  exact ⟨R, fun t => (orthogonal_maps_ball (R t) (hR t)).1,
    fun t => (orthogonal_maps_ball (R t) (hR t)).2, hc, h0, hπ⟩

/-- Scaling `[0, 1]` about its midpoint. Scale `1` does nothing, and scale `-1` flips. -/
noncomputable def segmentScale (a : ℝ) (ha : a ≠ 0) : ℝ ≃ᵃ[ℝ] ℝ :=
  AffineEquiv.homothetyUnitsMulHom (1 / 2 : ℝ) (Units.mk0 a ha)

private lemma sq_eq_one (a : ℝ) (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have hdiff : (a - 1) * (a + 1) = 0 := by
    calc (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hdiff with h | h
  · left; linarith
  · right; linarith

private lemma segmentScale_zero (a : ℝ) (ha : a ≠ 0) :
    segmentScale a ha 0 = (1 - a) / 2 := by
  simp only [segmentScale, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
    vsub_eq_sub, vadd_eq_add, Units.val_mk0, smul_eq_mul]
  ring

private lemma segmentScale_image (a : ℝ) (ha : a ≠ 0) (hsq : a ^ 2 = 1) :
    segmentScale a ha '' Icc 0 1 = Icc 0 1 := by
  rcases sq_eq_one a hsq with rfl | rfl
  · simp [segmentScale, Set.image_id]
  · ext x
    simp only [segmentScale, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
      Set.mem_image, Set.mem_Icc, vsub_eq_sub, vadd_eq_add, Units.val_mk0, smul_eq_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor <;> linarith [hy.1, hy.2]
    · intro hx
      refine ⟨1 - x, ?_, ?_⟩
      · constructor <;> linarith [hx.1, hx.2]
      · ring

/-- **One dimension cannot flip.** A continuous family of scales of the segment that starts
at doing nothing never reaches the flip. This is Step 1, read on the line. -/
theorem no_line_flip (a : ℝ → ℝ) (ha : ∀ t, a t ≠ 0) (hsq : ∀ t, a t ^ 2 = 1)
    (hcont : Continuous a) (h0 : a 0 = 1) (t : ℝ) : a t ≠ -1 := by
  intro ht
  have hid := classical_bit_cannot_flip_smoothly (fun s => segmentScale (a s) (ha s))
    (fun s => segmentScale_image (a s) (ha s) (hsq s)) ?_ ?_
  have hzero : segmentScale (a t) (ha t) 0 = 0 := hid t 0
  rw [segmentScale_zero, ht] at hzero
  linarith
  · have heq : (fun s => segmentScale (a s) (ha s) 0) = fun s => (1 - a s) / 2 := by
      funext s
      simp [segmentScale_zero]
    rw [heq]
    exact (continuous_const.sub hcont).div_const 2
  · simp [segmentScale_zero, h0]

/-- The same fact for a rotation of the line, which is multiplication by `±1`. -/
theorem no_smooth_flip_line (R : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
    (hR : ∀ t, (R t)ᵀ * R t = 1) (hcont : Continuous fun t => R t 0 0) (h0 : R 0 = 1)
    (t : ℝ) : R t 0 0 ≠ -1 := by
  have ha : ∀ t, R t 0 0 ≠ 0 := by
    intro t hz
    have h := congr_fun (congr_fun (hR t) 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, hz] at h
  have hsq : ∀ t, (R t 0 0) ^ 2 = 1 := by
    intro t
    have h := congr_fun (congr_fun (hR t) 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply] at h
    linarith
  have hstart : R 0 0 0 = 1 := by simp [h0, Matrix.one_apply_eq]
  exact no_line_flip (fun t => R t 0 0) ha hsq hcont hstart t

end Theory.Reversible
