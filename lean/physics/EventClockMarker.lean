import math.EventOmittedTest
import physics.EventFlashExample

/-!
# Selecting the unobserved orbit by two probabilities

The additional laboratory can be identified without supplying its
distance. One pair of normal readings selects it. A different
comparison on a later light-triggered probe tests the prediction.
-/
namespace Theory.EventGeometry.Spherical.Radial.Clocks
noncomputable section
open Real Set Orbital Optics JacobiEvolution JacobiEvolution.Coupled

def mark := exp (-π*(5999/4800:ℝ))

def Marked (S : Site) :=
  ∃ (Q : Mat) (_ : Normal.Aligned Q) (t : ℝ), 0 < t ∧
    Normal.zero (Full.sample (S.experiment Q) t) = mark ∧
    Normal.shift (Full.sample (S.experiment Q) t) = mark

theorem marker (S : Site) : Marked S ↔ S.vertical = 1/1200 := by
  constructor
  · rintro ⟨Q,q,t,_,a,b⟩
    have k := ((Normal.law S q t).equal (b.trans a.symm)).2
    rw [a,mark,Relational.cost,log_exp] at k
    rw [k]
    field_simp
    all_goals ring
  · intro v
    let u := √(1/1200:ℝ)
    have p : 0 < u := by unfold u; positivity
    have j : u < 2 := by unfold u; rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
    let t := (2*π-arcsin (u/2))/u
    have w : 0 < t := div_pos (by linarith only [arcsin_le_pi_div_two (u/2),pi_pos]) p
    have l : Normal.drift (1/1200) t = -(1/2) := by
      change sin (u*((2*π-arcsin (u/2))/u))/u = _
      rw [mul_div_cancel₀ _ p.ne',sin_two_pi_sub,sin_arcsin (by linarith) (by linarith)]
      field_simp
    have k := Normal.law S Normal.aligned_one t
    rw [v,l] at k
    refine ⟨1,Normal.aligned_one,t,w,?_⟩
    rw [k.plain,k.displaced,mark]
    norm_num

variable {I : Type*} {P : I → Snapshot} {G : Exterior} {U : Factor G} {F : Flash G}

namespace Survey
variable (f : Survey P U) (m : Isolated U) (k : benchmark P)
include f m k

theorem identifies (b : edge P < 400) (F : Flash G) :
    Marked (U.site F (U.allows m.energy F)) ↔ F.x = 400 := by
  rw [marker,U.vertical]
  refine ⟨fun t => ?_,fun x => (f.target m k x).tide⟩
  rw [f.photon m] at b
  have w := U.pos _ (below b)
  obtain ⟨a,q⟩ := f.derivatives m b.le
  have z : G.label 400 = 1200 := by
    rw [G.label_eq b.le,← mul_div_mul_left _ _ w.ne',← a,← q,k.1,k.2.1]
    norm_num
  apply G.labels.injOn F.above.le b.le
  rw [G.label_eq F.above.le,z,← inv_div]
  rw [Flash.orbit,Site.vertical,G.site_q] at t
  change G.A F.x / G.Q F.x = _ at t
  rw [t]; norm_num

theorem selected (b : edge P < 400) (a : Marked (U.site F (U.allows m.energy F))) :
    F.o = 20 ∧ Cap (U.receives F.x F.orbit.rider) (1/3) ∧
      Late U F m.energy ∧ (6 ≤ F.s → Test U F m.energy) := by
  have x := (f.identifies m k b F).mp a
  have y := f.target m k x
  have h := (f.forecast m F).1
  have z : opening P F.x = 1/3 := by
    rw [opening,x,k.1,k.2.1,k.2.2]
    norm_num
  rw [z] at h
  exact ⟨y.receiver,h,y.late,y.raw⟩

end Survey

theorem example_selected :
    ∃ (P : Index Halo.model.p 400 → Snapshot) (_ : Survey P Halo.factor),
      (∀ i, position P i ≠ 400) ∧ edge P < 400 ∧ benchmark P ∧
      Marked (Halo.factor.site Halo.pulse (Halo.factor.allows Halo.dominant Halo.pulse)) ∧
      Test Halo.factor Halo.pulse Halo.dominant ∧
      ∀ (H : Exterior) (V : Factor H) (m : Isolated V) (_ : Survey P V)
        (B : Flash H), Marked (V.site B (V.allows m.energy B)) →
        B.o = 20 ∧ Cap (V.receives B.x B.orbit.rider) (1/3) ∧ Late V B m.energy ∧
          (6 ≤ B.s → Test V B m.energy) := by
  obtain ⟨T,f,w,k,l,_⟩ := halo
  have b : edge T < 400 := by rw [f.photon Halo.admissible]; norm_num [Halo.model]
  exact ⟨T,f,w,b,k,(f.identifies Halo.admissible k b _).mpr Halo.parameters.1,l,
    fun _ _ m g _ a => g.selected m k b a⟩

end
end Theory.EventGeometry.Spherical.Radial.Clocks
