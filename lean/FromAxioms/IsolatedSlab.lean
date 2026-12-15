import FromAxioms.Bekenstein

/-!
# An isolated slab with a conserved entropy current

In one longitudinal dimension, represent the current by a stream function U.
Its derivatives are (-j,ρ) in (time,position). Thus the current may move inside
the slab. No flux through the two walls suffices for equality of the integrated
readings. The sheet coordinates use unit null speed and the same initial area.

The common budget charges the larger of the two local focusing costs, including
shear. This finite-interval calculation needs regular beams up to the final cut
as in Slab, with no perturbative expansion in G. Identifying this budget with a
rest mass is a separate issue even in weak gravity.
-/

namespace FromAxioms.IsolatedSlab
open Real Set MeasureTheory LightSheets Bekenstein
noncomputable section
variable {B C : Beam} {G ℏ L : ℝ} {p q : ℝ → ℝ}

/-- The stream function parametrizes a conserved current. The last two
equations are the measured fluxes (including the actual transverse area). -/
structure Current (B C : Beam) (L : ℝ) where
  U : ℝ × ℝ → ℝ
  D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)
  smooth : ∀ t ∈ Icc 0 L, ∀ x ∈ Icc 0 L, HasFDerivAt U (D (t,x)) (t,x)
  walls : ∀ x, x = 0 ∨ x = L → ∀ t ∈ Icc 0 L, D (t,x) (1,0) = 0
  right : ∀ t ∈ Icc 0 L, B.s t * B.area t = D (t,t) (1,1)
  left : ∀ t ∈ Icc 0 L, C.s t * C.area t = -D (t,L-t) (1,-1)

private theorem rev {t : ℝ} (ht : t ∈ Icc 0 L) : L - t ∈ Icc 0 L :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem entropy_eq (H : B.Conditions G ℏ L) (K : C.Conditions G ℏ L)
    (J : Current B C L) : B.entropy L = C.entropy L := by
  have len := H.length
  have wall (x : ℝ) (hx : x = 0 ∨ x = L) : J.U (L,x) = J.U (0,x) := by
    have hd : ∀ t ∈ uIcc 0 L, HasDerivAt (fun r => J.U (r,x)) 0 t := by
      rw [uIcc_of_le len]
      intro t ht
      rw [← J.walls x hx t ht]
      have hx' : x ∈ Icc 0 L := by rcases hx with rfl | rfl <;> simp [len]
      exact (J.smooth t ht x hx').comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_const (c := (0 : ℝ)))
    exact sub_eq_zero.mp (eq.symm.trans (by simp))
  have hr : B.entropy L = J.U (L,L) - J.U (0,0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => J.U (r,r))
      ?_ ((H.flow.mul H.area_continuous).intervalIntegrable_of_Icc len)
    rw [uIcc_of_le len]
    intro t ht
    rw [J.right t ht]
    exact (J.smooth t ht t ht).comp_hasDerivAt (f := fun r => (r,r)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))
  have hl : C.entropy L = -J.U (L,L-L) - -J.U (0,L-0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -J.U (r,L-r))
      ?_ ((K.flow.mul K.area_continuous).intervalIntegrable_of_Icc len)
    rw [uIcc_of_le len]
    intro t ht
    rw [J.left t ht]
    exact ((J.smooth t ht _ (rev ht)).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).const_sub L))).neg
  rw [hr, hl, sub_self, sub_zero, wall L (.inr rfl), wall 0 (.inl rfl)]
  ring

def envelope (L : ℝ) (p q : ℝ → ℝ) (x : ℝ) := max (p x) (q (L-x))

theorem common_budget (H : Slab B G ℏ L p) (K : Slab C G ℏ L q) (hG : 0 < G) :
    Slab B G ℏ L (envelope L p q) ∧
    Slab C G ℏ L (fun x => envelope L p q (L-x)) := by
  have hc : ContinuousOn (envelope L p q) (Icc 0 L) :=
    H.continuous.sup (K.continuous.comp (continuousOn_const.sub continuousOn_id)
      (fun _ hx => rev hx))
  refine ⟨⟨H.toConditions, H.unitArea, H.parallel, hc, ?_⟩,
    ⟨K.toConditions, K.unitArea, K.parallel, hc.comp (continuousOn_const.sub continuousOn_id)
      (fun _ hx => rev hx), ?_⟩⟩
  · intro x hx
    exact ⟨(H.budget x hx).1, (H.budget x hx).2.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))⟩
  · intro x hx
    unfold envelope
    rw [sub_sub_cancel]
    exact ⟨(K.budget x hx).1, (K.budget x hx).2.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))⟩

theorem width (H : Slab B G ℏ L p) (K : Slab C G ℏ L q) (J : Current B C L)
    (hG : 0 < G) (hh : 0 < ℏ) :
    B.entropy L ≤ π * L / ℏ * ∫ x in 0..L, envelope L p q x := by
  obtain ⟨h,k⟩ := common_budget H K hG
  have hb := paired_rays h k hG hh
  rw [← entropy_eq H.toConditions K.toConditions J] at hb
  linarith

end
end FromAxioms.IsolatedSlab
