import math.EventShellHidden
import math.EventFlashDecision

/-!
# A common, usable reading with incompatible inner areas

The same table and limiting interval pass the one-function vacuum
test. Once the radial coefficient is free, even adding the observed
angular radius leaves a whole interval of possible horizon areas.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled Filter Topology Matrix

variable {R : ℝ} (h : Layer.Allowed R) (F : Flash vacuum) (w : 11/4 ≤ F.s)

def common (p : Snapshot) : Record := ⟨p,F.longer,F.shadow⟩

theorem match_common {p : Snapshot} (a : F.accepts p) :
    Match (common F p) (factor R h) (copy h F w) := by
  refine ⟨scaled h F w,a.1,?_,?_,?_⟩
  · rw [same_site]; exact a.2
  · have k : (0 : ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl,by positivity⟩
    refine ⟨0,k,?_⟩
    rw [(arrivals h F w).2.2.1]
    exact (F.delays k).1.2.2
  · rw [same_site,show (copy h F w).x = F.x from rfl,all_directions h F.x F.above]
    exact F.silhouette

include w in
theorem alternative {p : Snapshot} (a : F.accepts p)
    {c : ℝ} (l : 1521/1600 ≤ c) (u : c ≤ 1) :
    ∃ (G : Exterior) (U : Factor G) (B : Flash G),
      U.Dominant ∧ Match (common F p) U B ∧ G.area = c*vacuum.area ∧
      (U.co B).arrival = F.co.arrival ∧ (U.counter B).arrival = F.counter.arrival ∧
      U.withMotion B = F.withMotion ∧ U.against B = F.against := by
  obtain ⟨r,m,q⟩ := all_fractions l u
  exact ⟨_,_,_,dominant m,match_common m F w a,q,arrivals m F w⟩

include w in
theorem change_of_class :
    ∃ p : Snapshot, (∃ t > 0, Seen p F.orbit t) ∧ F.accepts p ∧
      IdentifiesArea p F.longer ∧ lightSize p F.longer = size p ∧ estimate p = 16*π ∧
      ∀ c ∈ Icc (1521/1600 : ℝ) 1, ∃ (G : Exterior) (U : Factor G) (B : Flash G),
        U.Dominant ∧ Match (common F p) U B ∧ G.area = c*estimate p ∧
        (U.co B).arrival = F.co.arrival ∧ (U.counter B).arrival = F.counter.arrival ∧
        U.withMotion B = F.withMotion ∧ U.against B = F.against := by
  have o : (1 : Mat)*(1 : Mat)ᵀ = 1 := by simp
  have v := (F.orbit.usable 1 o).filter_mono (nhdsGT_le_nhdsNE _)
  obtain ⟨t,b,g⟩ := (eventually_mem_nhdsWithin.and v).exists
  let p := Full.sample (F.orbit.experiment 1) t
  have k : Seen p F.orbit t := ⟨1,o,rfl⟩
  have a : F.accepts p := ⟨g,t,k⟩
  have e := (F.saturation vacuum_dominant a).mpr (by norm_num [Exterior.D,densityTerm,vacuum])
  have y := (F.vacuum vacuum_dominant a e).1
  refine ⟨p,⟨t,b,k⟩,a,determines e,e,?_,fun c j => ?_⟩
  · rw [← y, Exterior.area]; change 4*π*4 = _; ring
  · rw [← y]; exact alternative F w a j.1 j.2

def witness : Flash vacuum :=
  ⟨23/8,9,by norm_num [vacuum],by norm_num [vacuum],by norm_num [vacuum]⟩

theorem example_source : 11/4 ≤ witness.s := by norm_num [witness]

end
end Theory.EventGeometry.Spherical.Radial.Shell
