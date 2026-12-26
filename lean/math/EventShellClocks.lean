import math.EventShellSurvey
import math.EventClockOptics
import math.EventRadialVacuum

/-!
# What the outer clock reconstruction leaves undetermined

The common tables below determine both outer metric coefficients.
The mass at the photon sphere gives a sharp upper bound on the
inner area. Every area in a nontrivial interval ending at that
bound occurs even with the same countable family of local clocks.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics Matrix JacobiEvolution.Coupled Filter Topology

namespace Clocks

def ceiling {I : Type*} (P : I → Snapshot) :=
  4*π*(√(edge P)*(1-radial P (edge P)))^2

theorem Survey.ceiling_area {I : Type*} {P : I → Snapshot} {G : Exterior} {U : Factor G}
    (v : Survey P U) (m : Isolated U) :
    G.area ≤ ceiling P ∧ (G.area = ceiling P ↔ U.EmptyTo (√G.p)) := by
  have a := U.bound m.energy (Optics.peak G)
  have b := sqrt_pos.mpr G.hh
  have q : ceiling P = 4*π*(U.mass (√G.p))^2 := by
    rw [ceiling,v.photon m,v.inverse_radial m le_rfl,Factor.mass,sq_sqrt G.p_pos.le]
  have k := pow_le_pow_left₀ b.le a 2
  rw [sq_sqrt G.hh.le] at k
  rw [q,Exterior.area,← U.equality m.energy (Optics.peak G)]
  refine ⟨mul_le_mul_of_nonneg_left k (by positivity),?_⟩
  rw [mul_right_inj' (by positivity : (4:ℝ)*π ≠ 0)]
  constructor
  · intro e
    rw [e,sqrt_sq (b.le.trans a)]
  · intro e
    rw [e,sq_sqrt G.hh.le]

end Clocks

namespace Shell

theorem isolated {R : ℝ} (h : Layer.Allowed R) : Clocks.Isolated (factor R h) := by
  refine ⟨?_,dominant h,2,?_⟩
  · refine ContinuousOn.congr (f:=vacuum.J) ?_
      (fun x (b : x ∈ Ioi (9:ℝ)) => ((shared h).data x (le_of_lt (mem_Ioi.mp b))).2.2)
    intro x b
    change 9 < x at b
    have k : 0 < x := by linarith
    change ContinuousWithinAt (fun y => -3/(2*y^2*√y)) _ x
    fun_prop (disch := positivity)
  · intro r k
    have p : √(9:ℝ) = 3 := by norm_num
    change √(9:ℝ) < r at k
    rw [p] at k
    have a : 0 < r := by linarith
    have u : 11/4 ≤ r := by linarith
    rw [Factor.mass,(unit h u).1,(inputs h a).1,(outer_values R u).1]
    exact le_of_eq (by field_simp; ring)

theorem shared_tables :
    ∃ P : Station → Snapshot, ∀ (R : ℝ) (h : Layer.Allowed R),
      Nonempty (Clocks.Survey P (factor R h)) := by
  have o : (1:Mat)*(1:Mat)ᵀ = 1 := by simp
  have k (i : Station) : ∃ t > 0, Full.Good (Full.sample ((beam i).orbit.experiment 1) t) := by
    have v := ((beam i).orbit.usable 1 o).filter_mono (nhdsGT_le_nhdsNE _)
    exact (eventually_mem_nhdsWithin.and v).exists
  choose t _ g using k
  refine ⟨fun i => Full.sample ((beam i).orbit.experiment 1) (t i),?_⟩
  intro R h
  choose l e using fun i => Clocks.lab_at (factor R h) (copy h (beam i) (high i))
    (scaled h (beam i) (high i))
  refine ⟨fun i => (beam i).x,fun i => (beam i).above,l,g,?_,(commonSurvey h).dense⟩
  intro i
  refine ⟨t i,1,o,?_⟩
  have a := e i
  rw [same_site] at a
  rw [← a]
  rfl

theorem sharp :
    ∃ P : Station → Snapshot, Clocks.edge P = 9 ∧ Clocks.ceiling P = vacuum.area ∧
      (∀ (G : Exterior) (U : Factor G), Clocks.Isolated U → Clocks.Survey P U →
        G.area ≤ vacuum.area ∧ (G.area = vacuum.area ↔ U.EmptyTo 3)) ∧
      ∀ c ∈ Icc (1521/1600:ℝ) 1, ∃ (G : Exterior) (U : Factor G), Clocks.Isolated U ∧
        Nonempty (Clocks.Survey P U) ∧ G.area = c*vacuum.area := by
  obtain ⟨P,v⟩ := shared_tables
  have h : Layer.Allowed 2 := by constructor <;> norm_num
  obtain ⟨f⟩ := v 2 h
  have z : Clocks.edge P = 9 := f.photon (isolated h)
  have k : Clocks.radial P 9 = 1/3 := by
    rw [f.inverse_radial (isolated h) (x:=9) le_rfl,(unit h (by norm_num : 11/4 ≤ √(9:ℝ))).1,
      ((shared h).data 9 le_rfl).1]
    norm_num [vacuum]
  have a : Clocks.ceiling P = vacuum.area := by
    rw [Clocks.ceiling,z,k,Exterior.area]
    norm_num [vacuum]
  refine ⟨P,z,a,?_,?_⟩
  · intro G U m t
    have b := t.ceiling_area m
    rw [a,← t.photon m,z,show √(9:ℝ) = 3 by norm_num] at b
    exact b
  · intro c m
    obtain ⟨r,b,e⟩ := all_fractions m.1 m.2
    exact ⟨_,_,isolated b,v _ b,e⟩

end Shell
end
end Theory.EventGeometry.Spherical.Radial
