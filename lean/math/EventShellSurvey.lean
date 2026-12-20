import math.EventEchoMetric
import math.EventShellDecision

/-!
# An identical countable survey for an interval of inner areas

The rational numbers only index a realized example. Recovery takes
a family of sets of probability tables and uses no arithmetic on
the index set. The same family admits all the shell realizations.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set Orbital Optics Matrix Echo

abbrev Station := {x : ℚ // (9:ℝ) < x}

def beam (i : Station) : Flash vacuum :=
  ⟨23/8,√(i.val:ℝ),witness.inner,witness.below,
    sqrt_lt_sqrt vacuum.p_pos.le i.property⟩

theorem high (i : Station) : 11/4 ≤ (beam i).s := example_source

theorem tagged (i : Station) : (beam i).x = (i.val:ℝ) :=
  sq_sqrt (le_trans (by norm_num : (0:ℝ) ≤ 9) i.property.le)

def observations (i : Station) : Tables :=
  range (gates (beam i).orbit 1 ((beam i).withMotion 0))

theorem infinite (i : Station) : (observations i).Infinite := by
  have k : (0:ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl,by positivity⟩
  exact ((beam i).delays k).1.distinct (beam i).orbit (Q:=1) (by simp)

variable {R : ℝ} (h : Layer.Allowed R)

theorem same_stream (i : Station) :
    gates ((factor R h).site (copy h (beam i) (high i)) (scaled h (beam i) (high i))) 1
      ((factor R h).withMotion (copy h (beam i) (high i)) 0) =
        gates (beam i).orbit 1 ((beam i).withMotion 0) := by
  rw [same_site,(arrivals h (beam i) (high i)).2.2.1]

theorem reads (i : Station) :
    Echo.Observed (observations i) (factor R h) (copy h (beam i) (high i)) := by
  refine ⟨scaled h (beam i) (high i),0,⟨le_rfl,by positivity⟩,1,by simp,?_⟩
  rw [same_stream]
  exact ⟨infinite i,by rw [observations,sdiff_self]; exact finite_empty⟩

def commonSurvey : Survey observations (factor R h) where
  flash i := copy h (beam i) (high i)
  fits := reads h
  dense a b l u := by
    obtain ⟨x,t,v⟩ := exists_rat_btwn u
    let i : Station := ⟨x,l.trans_lt t⟩
    refine ⟨i,?_⟩
    change (beam i).x ∈ _
    rw [tagged]
    exact ⟨t,v⟩

theorem common_locations :
    edge observations = 9 ∧ ∀ i : Station, location observations i = (i.val:ℝ) := by
  let f := commonSurvey (R:=2) (by constructor <;> norm_num)
  exact ⟨f.photon,fun i => (f.locate i).trans (tagged i)⟩

theorem common_areas (c : ℝ) (m : c ∈ Icc (1521/1600:ℝ) 1) :
    ∃ (G : Exterior) (U : Factor G), U.Dominant ∧ Nonempty (Survey observations U) ∧
      G.area = c*vacuum.area := by
  obtain ⟨r,b,e⟩ := all_fractions m.1 m.2
  exact ⟨_,_,dominant b,⟨commonSurvey b⟩,e⟩

theorem no_area :
    ¬∃ decode : (Station → Tables) → ℝ, ∀ (P : Station → Tables)
       (G : Exterior) (U : Factor G), U.Dominant → Survey P U → decode P = G.area := by
  rintro ⟨d,k⟩
  have z (c : ℝ) (m : c ∈ Icc (1521/1600:ℝ) 1) : d observations = c*vacuum.area := by
    obtain ⟨G,U,n,⟨f⟩,v⟩ := common_areas c m
    exact (k _ _ _ n f).trans v
  have p : 0 < vacuum.area := mul_pos (by positivity) vacuum.hh
  linarith only [p,z 1 (by constructor <;> norm_num),z (1521/1600) (by constructor <;> norm_num)]

end
end Theory.EventGeometry.Spherical.Radial.Shell
