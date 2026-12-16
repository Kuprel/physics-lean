import FromAxioms.WorldlineOrder

/-!
# Parallel timelike lines and equal displacements

Two parallel lines and a transversal give a plane. The image lines
cannot meet since the inverse preserves lines. To rule out skew images,
a second timelike transversal supplies a point in the image plane.
This argument needs no second spatial direction.
-/

namespace FromAxioms.TimelikeSteps

open CausalCone WorldlineOrder
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E × ℝ ≃ E × ℝ} {u v : E × ℝ}

/-- Parameterize the image line using the images at times zero and one. -/
theorem on_line (hf : PreservesWorldlines f) (p : E × ℝ) (hu : ‖u.1‖ < u.2) (t : ℝ) :
    ∃ a : ℝ, f (p + t • u) = f p + a • (f (p + u) - f p) := by
  obtain ⟨q, w, _, h⟩ := hf p u hu
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  obtain ⟨c, hc⟩ := h t
  rw [zero_smul, add_zero] at ha
  rw [one_smul] at hb
  have hne : b - a ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz, ← ha] at hb
    have e : u = 0 := add_left_cancel (by rw [add_zero, f.injective hb] : p + u = p + 0)
    simp [e] at hu
  refine ⟨(c - a) / (b - a), ?_⟩
  rw [hc, ha, hb, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, div_mul_cancel₀ _ hne,
    sub_smul]
  abel

/-- Reverse containment follows from line preservation by the inverse. -/
theorem preimage (hg : PreservesWorldlines f.symm) (h : CausalAuto f)
    (p : E × ℝ) (hu : ‖u.1‖ < u.2) (a : ℝ) :
    ∃ t : ℝ, f.symm (f p + a • (f (p + u) - f p)) = p + t • u := by
  have hp : Before p (p + u) := by simpa [Before] using hu
  obtain ⟨t, ht⟩ := on_line hg (f p) (u := f (p + u) - f p) ((h _ _).mp hp) a
  exact ⟨t, by simpa using ht⟩

private theorem disjoint (hg : PreservesWorldlines f.symm) (h : CausalAuto f)
    (p : E × ℝ) (hu : ‖u.1‖ < u.2) (hn : ¬∃ c : ℝ, v = c • u) (a b : ℝ) :
    f (p + v) + a • (f (p + v + u) - f (p + v)) ≠ f p + b • (f (p + u) - f p) := by
  intro eq
  obtain ⟨s, hs⟩ := preimage hg h (p + v) hu a
  obtain ⟨t, ht⟩ := preimage hg h p hu b
  rw [eq, ht, add_assoc, add_right_inj] at hs
  exact hn ⟨t - s, by rw [sub_smul, hs]; abel⟩

/-- A point on the displaced line also lies on the timelike transversal
from p − 2u to p + 2v. -/
private theorem in_plane (hf : PreservesWorldlines f) (p : E × ℝ) (hu : ‖u.1‖ < u.2)
    (hv : ‖v.1‖ < v.2) :
    ∃ a b : ℝ, f (p + v - u) = f p + a • (f (p + u) - f p) + b • (f (p + v) - f p) := by
  have ht : ‖(u + v).1‖ < (u + v).2 := (norm_add_le _ _).trans_lt (add_lt_add hu hv)
  have hd : ‖((2 : ℝ) • (u + v)).1‖ < ((2 : ℝ) • (u + v)).2 := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      smul_eq_mul]
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  obtain ⟨s, hs⟩ := on_line hf p hu (-2)
  obtain ⟨t, ht'⟩ := on_line hf p hv 2
  obtain ⟨r, hr⟩ := on_line hf (p + (-2 : ℝ) • u) hd (1 / 2)
  rw [show p + (-2 : ℝ) • u + (1 / 2 : ℝ) • (2 : ℝ) • (u + v) = p + v - u by module,
    show p + (-2 : ℝ) • u + (2 : ℝ) • (u + v) = p + (2 : ℝ) • v by module, hs, ht'] at hr
  exact ⟨s - r * s, r * t, by rw [hr]; module⟩

/-- Disjoint lines in the same image plane have parallel directions. -/
theorem parallel (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (h : CausalAuto f) (p : E × ℝ) (hu : ‖u.1‖ < u.2)
    (hv : ‖v.1‖ < v.2) (hn : ¬∃ c : ℝ, v = c • u) :
    ∃ s : ℝ, f (p + v + u) - f (p + v) = s • (f (p + u) - f p) := by
  obtain ⟨a, b, he⟩ := in_plane hf p hu hv
  obtain ⟨c, hc⟩ := on_line hf (p + v) hu (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at hc
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul, add_zero] at hc
    have e : u = 0 := sub_eq_self.mp (f.injective hc)
    simp [e] at hu
  have key : c • (f (p + v + u) - f (p + v)) =
      a • (f (p + u) - f p) + (b - 1) • (f (p + v) - f p) := by
    rw [← add_left_cancel_iff (a := f (p + v)), ← hc, he, sub_smul, one_smul]
    abel
  have hb : b - 1 = 0 := by
    by_contra hb
    have hh := congrArg (fun X : E × ℝ => (b - 1)⁻¹ • X) key
    rw [smul_add, inv_smul_smul₀ hb] at hh
    apply disjoint hg h p hu hn (-((b - 1)⁻¹ * c)) (-((b - 1)⁻¹ * a))
    rw [neg_smul, neg_smul, mul_smul, mul_smul, hh]
    abel
  rw [hb, zero_smul, add_zero] at key
  exact ⟨c⁻¹ * a, by rw [mul_smul, ← key, inv_smul_smul₀ hc0]⟩

/-- Opposite edges of a timelike parallelogram have equal increments. -/
theorem parallelogram (hf : PreservesWorldlines f) (hg : PreservesWorldlines f.symm)
    (h : CausalAuto f) (p : E × ℝ) (hu : ‖u.1‖ < u.2)
    (hv : ‖v.1‖ < v.2) (hn : ¬∃ c : ℝ, v = c • u) :
    f (p + v + u) - f (p + v) = f (p + u) - f p := by
  have hn' : ¬∃ c : ℝ, u = c • v := by
    rintro ⟨s, hs⟩
    by_cases hz : s = 0
    · simp [hs, hz] at hu
    exact hn ⟨s⁻¹, by rw [hs, inv_smul_smul₀ hz]⟩
  obtain ⟨a, ha⟩ := parallel hf hg h p hu hv hn
  obtain ⟨b, hb⟩ := parallel hf hg h p hv hu hn'
  rw [add_right_comm p u v] at hb
  have key : (b - 1) • (f (p + v) - f p) = (a - 1) • (f (p + u) - f p) := by
    rw [sub_smul, sub_smul, one_smul, one_smul, ← ha, ← hb]
    abel
  have h1 : b - 1 = 0 := by
    by_contra he
    apply disjoint hg h p hu hn 0 ((b - 1)⁻¹ * (a - 1))
    rw [zero_smul, add_zero, mul_smul, ← key, inv_smul_smul₀ he, add_sub_cancel]
  rw [sub_eq_zero.mp h1, one_smul] at hb
  rw [sub_eq_iff_eq_add.mp hb]
  abel

end
end FromAxioms.TimelikeSteps
