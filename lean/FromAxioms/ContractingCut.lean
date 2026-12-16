import FromAxioms.LightSheets

/-!
# Starting the entropy integral on a contracting cut

The initial entropy condition applies at the first cut of the integral.
A beam initially parallel at an earlier event may have acquired negative
expansion by then. A lower bound on the preceding null energy gives a
quantitative estimate without assuming an initial entropy inequality.
-/

namespace FromAxioms.LightSheets.Beam
noncomputable section
open Set Matrix Real Raychaudhuri Holography
open scoped Matrix.Norms.Operator

/-- Retain the actual area at the new origin. -/
def fromCut (B : Beam) (c : ℝ) : Beam where
  J t := B.J (c + t)
  V t := B.V (c + t)
  R t := B.R (c + t)
  T t := B.T (c + t)
  s t := B.s (c + t)
  ds t := B.ds (c + t)

variable {B : Beam} {G ℏ L c : ℝ}

theorem Evolution.symmetricAt (h : B.Evolution G ℏ L) (hc : c ∈ Ico 0 L) :
    (deformation B.J B.V c).IsSymm := by
  have hsub : Icc (0 : ℝ) c ⊆ Icc 0 L := Icc_subset_Icc_right hc.2.le
  exact twist_free_stays_twist_free B.J B.V B.K c
    (fun t ht => h.deviation t (hsub ht))
    (fun t ht => (h.regular t ⟨ht.1, ht.2.trans_lt hc.2⟩).ne')
    (fun t ht => tidal_symm (h.riemann t (hsub ht)))
    h.twistFree c (right_mem_Icc.mpr hc.1)

theorem Evolution.fromCut (h : B.Evolution G ℏ L) (hc : c ∈ Ico 0 L) :
    (B.fromCut c).Evolution G ℏ (L - c) := by
  have hall : MapsTo (fun t => c + t) (Icc 0 (L-c)) (Icc 0 L) :=
    fun t ht => ⟨add_nonneg hc.1 ht.1, by linarith [ht.2]⟩
  have hinner : MapsTo (fun t => c + t) (Ioo 0 (L-c)) (Ioo 0 L) :=
    fun t ht => ⟨add_pos_of_nonneg_of_pos hc.1 ht.1, by linarith [ht.2]⟩
  refine ⟨sub_nonneg.mpr hc.2.le, fun _ ht => h.riemann _ (hall ht),
    fun _ ht => h.einstein _ (hall ht), ?_, ?_, ?_, ?_, ?_,
    fun _ ht => h.gradient _ (hinner ht)⟩
  · intro t ht
    have hd := h.deviation _ (hall ht)
    exact ⟨hd.velocity.comp_const_add c t, hd.law.comp_const_add c t⟩
  · intro t ht
    exact h.regular (c + t) ⟨add_nonneg hc.1 ht.1, by linarith [ht.2]⟩
  · simpa only [deformation, Beam.fromCut, add_zero] using h.symmetricAt hc
  · exact h.flow.comp (continuousOn_const.add continuousOn_id) hall
  · intro t ht
    exact (h.rate _ (hinner ht)).comp_const_add c t


/-- If the energy along the approach is at least half the value at the
cut, focusing bounds the expansion there. Shear can only help. -/
theorem Evolution.focusing_at_cut (h : B.Evolution G ℏ L) (hG : 0 < G)
    (hc : c ∈ Ioo 0 L) (h₀ : expansion B.J B.V 0 ≤ 0)
    (he : ∀ t ∈ Ioo 0 c, B.energy c ≤ 2 * B.energy t) :
    expansion B.J B.V c ≤ -(4 * π * G * c * B.energy c) := by
  let d (t : ℝ) := -(deformation B.J B.V t * deformation B.J B.V t).trace - (B.K t).trace
  have hsub : Icc (0 : ℝ) c ⊆ Ico 0 L := fun t ht => ⟨ht.1, ht.2.trans_lt hc.2⟩
  have hd : ∀ t ∈ Icc 0 c, HasDerivAt (expansion B.J B.V) (d t) t := fun t ht =>
    raychaudhuri _ _ _ t (h.deviation t (Ico_subset_Icc_self (hsub ht)))
      (h.regular t (hsub ht)).ne'
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope _ d hc.1
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have ht' := hsub (Ioo_subset_Icc_self ht)
  have hm := Ico_subset_Icc_self ht'
  have hsq := trace_sq_symm_nonneg _ (h.symmetricAt ht')
  obtain ⟨f, hf⟩ := h.einstein t hm
  have htr : (B.K t).trace = 8 * π * G * B.energy t :=
    null_einstein (h.riemann t hm) _ _ f hf
  have hu : d t ≤ -(4 * π * G * B.energy c) := by
    unfold d
    rw [htr]
    linarith [mul_le_mul_of_nonneg_left (he t ht) (by positivity : 0 ≤ 4 * π * G)]
  rw [hs, sub_zero, div_le_iff₀ hc.1] at hu
  linarith

end
end FromAxioms.LightSheets.Beam
