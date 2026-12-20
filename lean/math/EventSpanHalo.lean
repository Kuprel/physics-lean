import math.EventFortyEight
import math.EventFiniteHalo

/-!
# A nonvacuum, omitted target for the finite metric result

Its source and receiver are separated by the photon sphere.
The source has radius six. No reference station needs to coincide
with the omitted subject. The candidate surveys are countable.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

theorem halo_share : share Halo.factor Halo.pulse.s Halo.pulse.o < 1 := by
  have k : missing Halo.factor Halo.pulse ≤ 0.3 := by
    apply (Sparse.Example.cost Halo.pulse le_rfl).trans
    rw [div_le_iff₀ (by positivity)]
    change 16*(1/6-1/(20:ℝ)) ≤ _
    linarith only [pi_gt_d4]
  have r : spinRatio Halo.pulse ^ 2 = 10 := by
    obtain ⟨_,_,a,_,v,_⟩ := Halo.parameters
    rw [spinRatio,Flash.ω,div_pow,sq_sqrt (Halo.model.rising _ Halo.model.hp.le).le,
      sq_sqrt (Halo.model.rising _ (Halo.model.hp.trans Halo.pulse.above).le).le,v,a]
    norm_num
  have s := faster Halo.pulse
  have b : 1/spinRatio Halo.pulse < 1/3 := one_div_lt_one_div_of_lt (by norm_num)
    (by nlinarith only [r,s])
  rw [share_eq]
  linarith only [k,b]

theorem halo_answer : conclusion Halo.factor Halo.pulse = ((20,160,1/3),401/640) := by
  obtain ⟨_,a,_,_,v,h,_⟩ := Halo.parameters
  rw [conclusion,Sparse.result,Halo.light.1,a,v,h]
  norm_num [Halo.pulse]

theorem halo_survey :
    ∃ (P : Clocks.Index Halo.model.p 400 → Pairs) (f : Survey P Halo.factor),
      (∀ i, (f.flash i).s = Halo.pulse.s) ∧ (∀ i, (f.flash i).x ≠ 400) := by
  obtain ⟨P,f,g,v⟩ := available Halo.factor Halo.pulse Halo.dominant 400
  exact ⟨P,f,g,fun i => by rw [← f.locate]; exact v i⟩

theorem halo_witness {V : Set Result} (v : V ∈ 𝓝 ((20,160,1/3),401/640)) :
    ∀ᶠ j in atTop, ∃ (A C : Flash Halo.model) (z : Evidence),
      Consistent Halo.factor A Halo.pulse C j z ∧ predicts V j z := by
  obtain ⟨P,f,s,_⟩ := halo_survey
  rw [← halo_answer] at v
  have b := records Halo.factor Halo.pulse (Halo.factor.allows Halo.dominant _)
    (d:=0) ⟨le_rfl,by positivity⟩
  obtain ⟨i,k,g,u,r,t,m,n,h⟩ := infer f b (of_dominant Halo.dominant) s halo_share v
  filter_upwards [h] with j e
  exact ⟨_,_,_,e⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
