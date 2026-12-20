import math.SpectralPrimitive
import math.Stone

/-!
# Propagating comparison of two time evolutions from an open interval

Use the sign convention U(t) = exp(−itH). For nonnegative energy the
coefficients of U(−t) are positive-frequency boundary values. Passing
to primitives avoids energy-domain conditions on the incoming vectors.
-/
namespace Theory.TimeEdge
noncomputable section
set_option autoImplicit false
open SpectralPrimitive Set MeasureTheory Filter Topology

/-- This is a condition on a single scalar function. -/
def Boundary (f : ℝ → ℂ) : Prop :=
  ∃ F V : ℂ → ℂ, (∀ z ∈ SpectralPrimitive.upper,
      HasDerivWithinAt F (V z) SpectralPrimitive.upper z) ∧
    F 0 = 0 ∧ ∀ t : ℝ, V t = f t

theorem of_integral {P : Type*} [MeasurableSpace P] {μ : Measure P} {E : P → ℝ}
    {f : P → ℂ} {g : ℝ → ℂ} (hf : Integrable f μ) (he : Measurable E)
    (hp : ∀ᵐ p ∂μ, 0 ≤ E p) (h : ∀ t : ℝ, value μ E f t = g t) : Boundary g :=
  ⟨primitive μ E f, value μ E f, fun _ hz => boundary_derivative hf he hp hz,
    by simp [primitive,prim,wave],h⟩

theorem compare_zero {f g : ℝ → ℂ} (hf : Boundary f) (hg : Boundary g)
    (h : f =ᶠ[𝓝 0] g) (t : ℝ) : f t = g t := by
  obtain ⟨F,V,a,b,c⟩ := hf
  obtain ⟨G,W,d,e,k⟩ := hg
  have h0 : ∀ᶠ u : ℝ in 𝓝 0, V u - W u = 0 := by
    filter_upwards [h] with u hu
    rw [c,k,hu,sub_self]
  have q := edge (F := fun z => F z - G z) (V := fun z => V z - W z)
    (fun z hz => (a z hz).sub (d z hz)) (by simp [b,e]) h0 t
  rw [c,k] at q
  exact sub_eq_zero.mp q

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {F : Stone.Flow H} {G : Stone.Flow K}

def Admissible (F : Stone.Flow H) := ∀ (P : H →L[ℂ] ℂ) (v : H),
  Boundary (fun t => P (F.U (-t) v))

theorem compare (hf : Admissible F) (hg : Admissible G)
    {P : H →L[ℂ] ℂ} {Q : K →L[ℂ] ℂ} {v : H} {w : K}
    {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, P (F.U (-t) v) = Q (G.U (-t) w)) (s : ℝ) :
    P (F.U s v) = Q (G.U s w) := by
  obtain ⟨r,ar,rb⟩ := exists_between hab
  have hr : ∀ᶠ t : ℝ in 𝓝 0, t + r ∈ Ioo a b :=
    (continuous_id.add continuous_const).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa using (show r ∈ Ioo a b from ⟨ar,rb⟩)))
  have k := compare_zero (hf P (F.U (-r) v)) (hg Q (G.U (-r) w)) (by
    filter_upwards [hr] with t ht
    simpa only [neg_add,F.add,G.add] using h _ ht) (-s-r)
  rw [← F.add, ← G.add, show -(-s-r) + -r = s by ring] at k
  exact k

end
end Theory.TimeEdge
