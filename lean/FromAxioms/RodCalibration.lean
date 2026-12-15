import FromAxioms.SignalAccess

/-!
# A common transverse rod standard

Light signals allow a dilation. To compare units, suppose a separation
judged simultaneous in both frames never has greater length in the second
frame. Apply the same rule to the inverse to get equality. We prove that
there is a nonzero such separation for every pair of frames when space
has dimension at least two. This fixes the scale of the causal map and
gives clock reciprocity for the entire group, including translations.

The rod comparison is an extra physical input. A group of dilations
passes the signal test and fails the comparison.
-/

namespace FromAxioms.RodCalibration
open Causality CausalCone CausalAffine CausalLorentz SignalAccess Module

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))} {send : E × ℝ → E × ℝ → Prop}

/-- No expansion of a transverse standard, expressed using only spatial
lengths and simultaneity in the two coordinate systems. -/
def Rods (G : Subgroup (Equiv.Perm (E × ℝ))) : Prop :=
  ∀ g ∈ G, ∀ p q, (q-p).2 = 0 → (g q-g p).2 = 0 →
    ‖(g q-g p).1‖ ≤ ‖(q-p).1‖

omit [InnerProductSpace ℝ E] in
theorem Rods.agree (h : Rods G) {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G)
    {p q : E × ℝ} (t : (q-p).2 = 0) (t' : (g q-g p).2 = 0) :
    ‖(g q-g p).1‖ = ‖(q-p).1‖ := by
  refine le_antisymm (h g hg p q t t') ?_
  simpa using h g⁻¹ (G.inv_mem hg) (g p) (g q) t' (by simpa)

/-- A scalar time coordinate cannot distinguish every vector of a
space of dimension at least two. -/
theorem transverse (hE : 2 ≤ finrank ℝ E) (L : (E × ℝ) →L[ℝ] (E × ℝ)) :
    ∃ x : E, x ≠ 0 ∧ (L (x,0)).2 = 0 := by
  let T : E →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ ∘ₗ L.toLinearMap ∘ₗ LinearMap.inl ℝ E ℝ
  have h : ¬ Function.Injective T := by
    intro hi
    have hle := T.finrank_le_finrank_of_injective hi
    rw [Module.finrank_self] at hle
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u,v,he,hn⟩ := h
  refine ⟨u-v,sub_ne_zero.mpr hn,?_⟩
  change T (u-v) = 0
  rw [map_sub, he, sub_self]

/-- Fix the dilation in Zeeman's conclusion before comparing clock rates. -/
theorem scale_one (hE : 2 ≤ finrank ℝ E) (hc : c ≠ 0) (hr : Rods G)
    {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G) {s : ℝ} (hs : 0 < s)
    {L : (E × ℝ) →L[ℝ] (E × ℝ)}
    (hL : ∀ v w, mink (L v) (L w) = mink v w)
    (aff : ∀ p, rescale hc g p = rescale hc g 0 + s • L p) : s = 1 := by
  obtain ⟨x,hx,ht⟩ := transverse hE L
  have d : stretch c (g (x,0) - g 0) = s • L (x,0) := by
    have e := aff (x,0)
    rw [rescale_apply, rescale_apply, map_zero, stretch_apply c⁻¹, mul_zero] at e
    rw [map_sub, e, add_sub_cancel_left]
  have t : (g (x,0) - g 0).2 = 0 := by
    have k := congrArg Prod.snd d
    rw [stretch_apply, Prod.smul_snd, ht, smul_zero] at k
    exact (mul_eq_zero.mp k).resolve_left hc
  have len : ‖(g (x,0) - g 0).1‖ = ‖x‖ := by
    simpa using hr.agree hg (p := 0) (q := (x,0)) (by simp) t
  have nl : ‖(L (x,0)).1‖ = ‖x‖ := by
    have u := hL (x,0) (x,0)
    rw [mink_self, mink_self, ht] at u
    simpa using u
  have d' : (g (x,0) - g 0).1 = s • (L (x,0)).1 := congrArg Prod.fst d
  rw [d', norm_smul, Real.norm_of_nonneg hs.le, nl] at len
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (len.trans (one_mul _).symm)

/-- Reciprocity follows for every group element. It need not be a boost. -/
theorem relativity (hE : 2 ≤ finrank ℝ E) (h : Signals c G send) (hr : Rods G) :
    Causality.Relativity c G := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  refine ⟨h.speed, h.influence, ?_⟩
  intro g hg
  have hc := h.speed.ne'
  have forward := h.influence g hg
  have back := h.influence g⁻¹ (G.inv_mem hg)
  have hf := causalAuto_rescale (g := g) hc forward back
  obtain ⟨lam,hl,L,hL,ht,aff⟩ := zeeman hE hf
  have unit := scale_one hE hc hr hg (Real.sqrt_pos.mpr hl) hL aff
  simp only [unit, one_smul] at aff
  obtain ⟨L', hL'⟩ := affine_of_causal hE (causalAuto_rescale (g := g.symm) hc back forward)
  have rates := (lorentz_causalAuto L.toLinearMap hL ht (rescale hc g 0) (rescale hc g)
    (fun p => (aff p).trans (add_comm _ _))).2
  change rate g = rate g.symm
  rw [rate_rescale hc g aff, rate_rescale hc g.symm hL']
  exact rates

/-- An actual model. The full Poincaré group passes both tests. -/
theorem protocols_and_rods (hE : 2 ≤ finrank ℝ E) (h : Causality.Relativity c G) :
    Signals c G (Trip (· < c)) ∧ Signals c G (Flash c) ∧ Rods G := by
  refine ⟨⟨h.speed,Or.inl rfl,?_⟩,⟨h.speed,Or.inr rfl,?_⟩,?_⟩
  · intro g hg p q
    simpa only [slow_iff h.speed] using h.influence g hg p q
  · intro g hg p q hpq
    have hc := h.speed.ne'
    have hf := causalAuto_rescale (g := g) hc (h.influence g hg)
      (h.influence g⁻¹ (G.inv_mem hg))
    have iff (a b : E × ℝ) : Flash c a b ↔ LightBefore (stretch c a) (stretch c b) := by
      rw [flash_iff, lightBefore_iff_mink, ← map_sub, mink_self, stretch_apply]
      change _ ↔ ‖(b-a).1‖ ^ 2 - (c * (b-a).2) ^ 2 = 0 ∧ 0 < c * (b-a).2
      constructor
      · rintro ⟨t,d⟩
        exact ⟨by rw [d, sub_self], mul_pos h.speed t⟩
      · rintro ⟨e,t⟩
        exact ⟨pos_of_mul_pos_right t h.speed.le,
          (sq_eq_sq₀ (norm_nonneg _) t.le).mp (sub_eq_zero.mp e)⟩
    have k := (lightBefore_map hf _ _).mp ((iff _ _).mp hpq)
    rw [rescale_apply, rescale_apply, inv_stretch hc, inv_stretch hc] at k
    exact (iff _ _).mpr k
  · intro g hg p q t t'
    obtain ⟨L,hL,_,aff⟩ := poincare_of_relativity hE h hg
    have u := hL (q-p) (q-p)
    have d : g q - g p = L (q-p) := by rw [aff, aff p, map_sub]; abel
    rw [← d, minkC_self, minkC_self, t, t'] at u
    simp at u
    exact u.le

/-- Signals alone do not calibrate units. -/
theorem dilation (hc : 0 < c) (hE : 2 ≤ finrank ℝ E) :
    Signals c (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) (Trip (· < c)) ∧
      ¬ Rods (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) := by
  obtain ⟨order,_,_,_,no,_⟩ := dilation_not_relativity (E := E) (c := c)
  have h : Signals c (dilationGroup : Subgroup (Equiv.Perm (E × ℝ))) (Trip (· < c)) := by
    refine ⟨hc,Or.inl rfl, fun g hg p q => ?_⟩
    simpa only [slow_iff hc] using order g hg p q
  exact ⟨h,fun r => no (relativity hE h r)⟩

end
end FromAxioms.RodCalibration
