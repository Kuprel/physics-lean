import math.ConicalMetric
import math.BTZEscape

/-!
# Escape from the charged spherical geometry

The causal cone uses the full four-dimensional metric. Radial escape
is witnessed by a curve at fixed angles. For the converse even angular
signals are bounded by the outgoing radial speed.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology
open BTZQuotient (Radii)

def Future (L m e r θ u w i j : ℝ) : Prop :=
  0 ≤ u ∧ (u = 0 → w ≤ 0) ∧ interval L m e r θ u w i j ≤ 0

/-- A future signal escaping the chart at infinite radius at finite
advanced time and with convergent angles. The parameter is arbitrary. -/
def Escapes (L m e r : ℝ) : Prop :=
  ∃ (T : ℝ) (v y θ φ u w i j : ℝ → ℝ) (t α β : ℝ), 0 < T ∧ y 0 = r ∧
    (∀ s ∈ Ico 0 T, 0 < y s ∧ θ s ∈ Ioo 0 π) ∧ ContinuousOn u (Ico 0 T) ∧
    (∀ s ∈ Ico 0 T, HasDerivAt v (u s) s ∧ HasDerivAt y (w s) s ∧
      HasDerivAt θ (i s) s ∧ HasDerivAt φ (j s) s ∧
      Future L m e (y s) (θ s) (u s) (w s) (i s) (j s)) ∧
    Tendsto v (𝓝[<] T) (𝓝 t) ∧ Tendsto θ (𝓝[<] T) (𝓝 α) ∧
    Tendsto φ (𝓝[<] T) (𝓝 β) ∧ Tendsto y (𝓝[<] T) atTop

variable {L G m M e J r p q θ u w i j ω : ℝ}

theorem Future.lightcone (h : Future L m e r θ u w i j) (hr : 0 < r) :
    2*u*w - lapse L m e r*u^2 ≤ 0 := by
  have h1 := h.2.2
  rw [line] at h1
  have b := nonpos_of_mul_nonpos_right h1 hr
  have hn : 0 ≤ sectionScale L*(i^2+sin θ^2*j^2) := by unfold sectionScale; positivity
  linarith

theorem fastest (hr : 0 < r) (hu : 0 < u) (L m e θ : ℝ) :
    IsGreatest {w : ℝ | ∃ i j, Future L m e r θ u w i j} (u*lapse L m e r/2) := by
  constructor
  · refine ⟨0,0,hu.le,fun z => (hu.ne' z).elim,?_⟩
    rw [line]
    exact le_of_eq (by ring)
  rintro _ ⟨_,_,h⟩
  apply le_of_mul_le_mul_left _ hu
  linarith [h.lightcone hr]

theorem Future.horizontal (h : Future L (8*G*M) (4*G*J) r θ u w i j) (hr : 0 < r) :
    BTZQuotient.Future L G M J r u w (4*G*J*u/r^2) := by
  refine ⟨h.1,h.2.1,?_⟩
  rw [BTZQuotient.cone _ _ _ _ _ _ _ hr,sub_self]
  simpa [dictionary] using h.lightcone hr

theorem projection (hr : 0 < r) (h : BTZQuotient.Future L G M J r u w ω) (θ : ℝ) :
    Future L (8*G*M) (4*G*J) r θ u w 0 0 := by
  refine ⟨h.1,h.2.1,?_⟩
  have a := h.2.2
  rw [BTZQuotient.cone _ _ _ _ _ _ _ hr] at a
  rw [line,dictionary]
  apply mul_nonpos_of_nonneg_of_nonpos hr.le
  linarith [sq_nonneg (r*(ω-4*G*J*u/r^2))]

theorem projected (h : BTZQuotient.Escapes L G M J r) :
    Escapes L (8*G*M) (4*G*J) r := by
  obtain ⟨T,v,y,x,U,W,o,t,z,ht,h0,hy,cu,d,hv,_,ey⟩ := h
  refine ⟨T,v,y,fun _ => π/2,fun _ => 0,U,W,fun _ => 0,fun _ => 0,t,π/2,0,
    ht,h0,fun s hs => ⟨hy s hs,pi_div_two_pos,show π/2 < π by linarith [pi_pos]⟩,cu,?_,
    hv,tendsto_const_nhds,tendsto_const_nhds,ey⟩
  intro s hs
  obtain ⟨dv,dy,_,f⟩ := d s hs
  exact ⟨dv,dy,hasDerivAt_const s _,hasDerivAt_const s _,projection (hy s hs) f _⟩

theorem escape_iff (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) :
    Escapes L (8*G*M) (4*G*J) r ↔ p < r := by
  refine ⟨?_,fun hr => projected (h.escapes hL hG hr)⟩
  rintro ⟨T,v,y,A,B,V,W,I,K,t,z,z',ht,h0,hy,cu,d,_,_,_,ey⟩
  have hse : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hsp : ∀ᶠ s in 𝓝[<] T, 0 < s := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)
  obtain ⟨s,hs,hs',he⟩ := (hse.and (hsp.and (ey.eventually (eventually_gt_atTop p)))).exists
  have sub : Icc 0 s ⊆ Ico 0 T := fun a ha => ⟨ha.1,ha.2.trans_lt hs⟩
  refine lt_of_not_ge fun hr => he.not_ge ?_
  refine h.trapped (ω := fun a => 4*G*J*V a/(y a)^2) (w := W) hL hG hs'.le
    (h0.trans_le hr) (fun a ha => (hy a (sub ha)).1)
    (fun a ha => (d a (sub ha)).2.1.continuousAt.continuousWithinAt) (cu.mono sub)
    (fun a ha => (d a (sub (Ioo_subset_Icc_self ha))).2.1) ?_
  intro x hx
  have z0 := sub (Ioo_subset_Icc_self hx)
  exact (d x z0).2.2.2.2.horizontal (hy x z0).1

end
end Theory.ThermalSphere
