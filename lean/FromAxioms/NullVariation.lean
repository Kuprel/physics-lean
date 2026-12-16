import FromAxioms.NullIndex

/-!
# Constructing a longitudinal correction for a transverse variation

Use affine coordinate t along a null ray. Vary the screen coordinate
by εX and the complementary null coordinate by ε²Z. A negative index
allows Z to be chosen so the leading squared speed is the same strictly
negative constant on both sides of the corner. The perturbed curve
starts on the initial surface and ends at the original endpoint.
-/
namespace FromAxioms.HorizonCuts
open Matrix Raychaudhuri Set MeasureTheory
noncomputable section
variable {a b : ℝ}

structure Lift (f : ℝ → ℝ) (a b δ : ℝ) (Z U : ℝ → ℝ) : Prop where
  diff : ∀ t ∈ Icc a b, HasDerivAt Z (U t) t
  cont : ContinuousOn U (Icc a b)
  speed : ∀ t ∈ Icc a b, f t - 2*U t = -δ

theorem primitive (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (δ c : ℝ) :
    ∃ Z U, Lift f a b δ Z U ∧ Z a = c ∧
      2*(Z b-c) = (∫ t in a..b, f t) + δ*(b-a) := by
  let g := (Icc a b).domRestrict f ∘ projIcc a b hab
  have hg : Continuous g := hf.domRestrict.comp continuous_projIcc
  have he (t : ℝ) (ht : t ∈ Icc a b) : g t = f t := by
    simp [g,projIcc_of_mem hab ht]
  let Z (s : ℝ) := c + ((∫ t in a..s, g t) + δ*(s-a))/2
  refine ⟨Z,fun t => (g t + δ)/2,⟨?_, by fun_prop, ?_⟩,?_,?_⟩
  · intro t _
    have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
    simpa only [mul_one] using!
      ((h.add (((hasDerivAt_id' t).sub_const a).const_mul δ)).div_const 2).const_add c
  · intro t ht
    rw [he t ht]
    ring
  · simp [Z]
  · have e : (∫ t in a..b, g t) = ∫ t in a..b, f t :=
      intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact fun t ht => he t ht)
    unfold Z
    rw [e]
    ring

theorem Segment.action {X D : ℝ → Transverse} {K : ℝ → Screen}
    (h : Segment X D a b) (hk : ContinuousOn K (Icc a b)) :
    ContinuousOn (fun t => integrand (K t) (X t) (D t)) (Icc a b) := by
  have hx : ContinuousOn X (Icc a b) := fun t ht => (h.1 t ht).continuousAt.continuousWithinAt
  rw [continuousOn_iff_continuous_domRestrict]
  exact (h.2.domRestrict.dotProduct h.2.domRestrict).sub
    ((hk.domRestrict.matrix_mulVec hx.domRestrict).dotProduct hx.domRestrict)

def height (A : Screen) (x : Transverse) := ((A *ᵥ x) ⬝ᵥ x)/2

theorem negative_index {A : Screen} {K : ℝ → Screen} {L : ℝ}
    (hk : ContinuousOn K (Icc 0 L)) (bad : ¬ Minimizing A K L) :
    ∃ s ∈ Ico (0:ℝ) L, ∃ X D Y E : ℝ → Transverse, ∃ δ : ℝ, ∃ Z U W V : ℝ → ℝ,
      Segment X D 0 s ∧ Segment Y E s L ∧ X s = Y s ∧ Y L = 0 ∧ 0 < δ ∧
      Lift (fun t => integrand (K t) (X t) (D t)) 0 s δ Z U ∧
      Lift (fun t => integrand (K t) (Y t) (E t)) s L δ W V ∧
      Z 0 = height A (X 0) ∧ Z s = W s ∧ W L = 0 := by
  unfold Minimizing at bad
  push Not at bad
  obtain ⟨s,hs,X,D,Y,E,hx,hy,hxy,hyL,hn⟩ := bad
  let I := (A *ᵥ X 0) ⬝ᵥ X 0 + (∫ t in (0:ℝ)..s, integrand (K t) (X t) (D t)) +
    ∫ t in s..L, integrand (K t) (Y t) (E t)
  have hL := hs.1.trans_lt hs.2
  let δ := -I/L
  have hd : 0 < δ := div_pos (neg_pos.mpr hn) hL
  have hδ : δ*L = -I := div_mul_cancel₀ _ hL.ne'
  obtain ⟨Z,U,hz,h0,hsz⟩ := primitive hs.1 (Segment.action hx
    (hk.mono (Icc_subset_Icc_right hs.2.le))) δ (height A (X 0))
  obtain ⟨W,V,hw,hsw,hwL⟩ := primitive hs.2.le (Segment.action hy
    (hk.mono (Icc_subset_Icc_left hs.1))) δ (Z s)
  refine ⟨s,hs,X,D,Y,E,δ,Z,U,W,V,hx,hy,hxy,hyL,hd,hz,hw,h0,hsw.symm,?_⟩
  unfold height at hsz
  unfold I at hδ
  linarith only [hsz,hwL,hδ]
end
end FromAxioms.HorizonCuts
