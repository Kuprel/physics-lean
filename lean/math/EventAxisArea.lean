import math.EventAxisMarker
import math.EventShellClocks

/-!
# Identical single-flash data and a sharp upper bound on area

A common countable array of pairs has a continuum of realizations.
Every inner area from 1521/1600 through 1 times the upper bound
occurs, even for isolated dominant sources. The inequality and its
equality test only use the dominant inequalities.
-/
namespace Theory.EventGeometry.Spherical.Radial
noncomputable section
open Real Set Orbital Optics AxisSurvey

namespace AxisSurvey

def ceiling {I : Type*} (P : I → Pairs) :=
  4*π*(√(edge P)*(1-radial P (√(edge P))))^2

theorem Survey.ceiling_area {I : Type*} {P : I → Pairs} {G : Exterior} {U : Factor G}
    (v : Survey P U) (m : U.Dominant) :
    G.area ≤ ceiling P ∧ (G.area = ceiling P ↔ U.EmptyTo (√G.p)) := by
  have a := U.bound m (Optics.peak G)
  have b := sqrt_pos.mpr G.hh
  have q : ceiling P = 4*π*(U.mass (√G.p))^2 := by
    rw [ceiling,v.photon,(v.metric (le_refl (√G.p))).2,Factor.mass]
  have k := pow_le_pow_left₀ b.le a 2
  rw [sq_sqrt G.hh.le] at k
  rw [q,Exterior.area,← U.equality m (Optics.peak G)]
  refine ⟨mul_le_mul_of_nonneg_left k (by positivity),?_⟩
  rw [mul_right_inj' (by positivity : (4:ℝ)*π ≠ 0)]
  constructor
  · intro e
    rw [e,sqrt_sq (b.le.trans a)]
  · intro e
    rw [e,sq_sqrt G.hh.le]

end AxisSurvey

namespace Shell

def stream (i : Station) : Pairs :=
  fun n => Normal.gatePair (beam i).orbit 1 ((beam i).against (2*π) n)

variable {R : ℝ} (h : Layer.Allowed R)

theorem axis_read (i : Station) :
    Recorded (stream i) (factor R h) (copy h (beam i) (high i)) 0 := by
  refine ⟨scaled h (beam i) (high i),⟨le_rfl,by positivity⟩,fun n => ⟨1,Normal.aligned_one,?_⟩⟩
  rw [Factor.counterPair,same_site,(arrivals h (beam i) (high i)).2.2.2,sub_zero]
  rfl

def axisSurvey : Survey stream (factor R h) where
  flash i := copy h (beam i) (high i)
  fits := axis_read h
  dense := (commonSurvey h).dense
  common _ _ := rfl

theorem axis_sharp :
    edge stream = 9 ∧ AxisSurvey.ceiling stream = vacuum.area ∧
    (∀ (G : Exterior) (U : Factor G), U.Dominant → Survey stream U →
      G.area ≤ vacuum.area ∧ (G.area = vacuum.area ↔ U.EmptyTo 3)) ∧
    ∀ c ∈ Icc (1521/1600:ℝ) 1, ∃ (G : Exterior) (U : Factor G),
      Clocks.Isolated U ∧ Nonempty (Survey stream U) ∧ G.area = c*vacuum.area := by
  have b : Layer.Allowed 2 := by constructor <;> norm_num
  let f := axisSurvey b
  have z : edge stream = 9 := f.photon
  have k : radial stream 3 = 1/3 := by
    have m : √(profile 2 b).p ≤ 3 := by change √(9:ℝ) ≤ 3; norm_num
    rw [(f.metric m).2,(unit b (by norm_num : (11:ℝ)/4 ≤ 3)).1,
      ((shared b).data (3^2) (by norm_num [vacuum])).1]
    norm_num [vacuum]
  have a : AxisSurvey.ceiling stream = vacuum.area := by
    rw [AxisSurvey.ceiling,z,show √(9:ℝ) = 3 by norm_num,k,Exterior.area]
    norm_num [vacuum]
  refine ⟨z,a,?_,?_⟩
  · intro G U m t
    have y := t.ceiling_area m
    rw [a,← t.photon,z,show √(9:ℝ) = 3 by norm_num] at y
    exact y
  · intro c m
    obtain ⟨r,x,e⟩ := all_fractions m.1 m.2
    exact ⟨_,_,isolated x,⟨axisSurvey x⟩,e⟩

end Shell
end
end Theory.EventGeometry.Spherical.Radial
