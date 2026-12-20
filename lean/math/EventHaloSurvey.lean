import math.EventHaloStress
import math.EventFlashExample

/-!
# Leaving an orbit out of the survey

A countable family of usable tables can omit any one specified
squared radius. In the example the survey omits radius 20. Both
the angular threshold and the limiting arrival intervals there
are recovered exactly.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Filter Topology Matrix Orbital Optics JacobiEvolution.Coupled

namespace Clocks
variable {G : Exterior} {U : Factor G}

abbrev Index (p x : ℝ) := {q : ℚ // p < q ∧ (q:ℝ) ≠ x}

theorem cover (p x a b : ℝ) (h : p ≤ a) (u : a < b) :
    ∃ i : Index p x, (i.val:ℝ) ∈ Ioo a b := by
  obtain ⟨y,c,d⟩ := exists_between u
  rcases le_total x y with e|e
  · obtain ⟨t,l,k⟩ := exists_rat_btwn d
    exact ⟨⟨t,h.trans_lt (c.trans l),(e.trans_lt l).ne'⟩,c.trans l,k⟩
  · obtain ⟨t,l,k⟩ := exists_rat_btwn c
    exact ⟨⟨t,h.trans_lt l,(k.trans_le e).ne⟩,l,k.trans d⟩

theorem available (n : U.Dominant) (x : ℝ) :
    ∃ (P : Index G.p x → Snapshot) (f : Survey P U),
      (∀ i, f.x i ≠ x) ∧ ∀ i, ∃ t > 0, Seen (P i) (f.S i) t := by
  let z (i : Index G.p x) : ℝ := i.val
  have b (i : Index G.p x) : G.p < z i := i.property.1
  let S i := lab U (z i) (b i) (fits n (b i))
  have o : (1:Mat)*(1:Mat)ᵀ = 1 := by simp
  have k (i : Index G.p x) : ∃ t > 0, Full.Good (Full.sample ((S i).experiment 1) t) := by
    have m := ((S i).usable 1 o).filter_mono (nhdsGT_le_nhdsNE _)
    exact (eventually_mem_nhdsWithin.and m).exists
  choose t a g using k
  let P i := Full.sample ((S i).experiment 1) (t i)
  have r (i : Index G.p x) : Seen (P i) (S i) (t i) := ⟨1,o,rfl⟩
  let f : Survey P U := ⟨z,b,fun i => fits n (b i),g,fun i => ⟨_,r i⟩,cover _ x⟩
  exact ⟨P,f,fun i => i.property.2,fun i => ⟨t i,a i,r i⟩⟩

end Clocks

namespace Halo

def pulse : Flash model :=
  ⟨6,20,by norm_num [model],by norm_num [model],by norm_num [model]⟩

theorem parameters :
    pulse.x = 400 ∧ model.F pulse.x = 5/8 ∧ model.A pulse.x = 1/2560 ∧
    model.Q pulse.x = 15/32 ∧ model.A model.p = 1/256 ∧
    factor.D pulse.o = 401/400 ∧ pulse.orbit.vertical = 1/1200 := by
  have v : pulse.orbit.vertical = 1/1200 := by
    rw [Flash.orbit,Site.vertical,model.site_q]
    norm_num [Exterior.site,Exterior.Q,Flash.x,pulse,model,a,f]
  exact ⟨by norm_num [Flash.x,pulse],by norm_num [Flash.x,pulse,model,f],
    by norm_num [Flash.x,pulse,model,a],by norm_num [Exterior.Q,Flash.x,pulse,model,a,f],
    by norm_num [model,a],by norm_num [factor,pulse,d,e],v⟩

theorem light :
    pulse.shadow = 1/3 ∧
    pulse.longer = √(15/32:ℝ)*(2*π/(1/16-√(1/2560:ℝ))) ∧
    pulse.shorter = √(15/32:ℝ)*(2*π/(1/16+√(1/2560:ℝ))) := by
  obtain ⟨x,_,q,u,m,_⟩ := parameters
  rw [Flash.shadow,Flash.longer,Flash.shorter,Flash.clock,Flash.ω,u,q,m,x]
  norm_num

theorem angular : AngularRange (factor.receives pulse.x pulse.orbit.rider) 35.26 35.27 := by
  rw [← factor.threshold pulse.above]
  obtain ⟨u,α,p,k,c⟩ := pulse.silhouette
  rw [light.1] at k
  exact ⟨u,α,p,c,degree_interval p ⟨k.ge,k.le⟩ (by norm_num)
    (by norm_num [lowTest]) (by norm_num [highTest])⟩

theorem omitted :
    ∃ (P : Clocks.Index model.p 400 → Snapshot) (_ : Clocks.Survey P factor),
      (∀ i, Clocks.position P i ≠ 400) ∧ Clocks.edge P = 64 ∧
      Clocks.radial P 400 = 401/640 ∧ Clocks.temporal P 400 = 160 ∧
      Clocks.opening P 400 = 1/3 ∧ Clocks.long P 400 = pulse.longer ∧
      Clocks.short P 400 = pulse.shorter := by
  obtain ⟨P,g,v,_⟩ := Clocks.available dominant 400
  obtain ⟨x,_,_⟩ := parameters
  have h := g.light admissible pulse
  rw [light.1,x] at h
  refine ⟨P,g,fun i => by rw [g.location admissible]; exact v i,g.photon admissible,?_,?_,h⟩
  · rw [g.inverse_radial admissible (by norm_num [model])]
    norm_num [factor,model,d,e,f]
  · rw [g.profile admissible (by norm_num [model])]
    norm_num [model,a,f]

end Halo
end
end Theory.EventGeometry.Spherical.Radial
