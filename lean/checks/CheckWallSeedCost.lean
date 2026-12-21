import checks.CheckWallWideScore
import math.WallSeedScore

/-!
# Correlation sums for a row of wall observables

The ordinary correlation matrix has the same entries as the
time reflection form on the two walls. A row sum bound is enough
to control the cost of adding all the copies together.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences

variable {g : GaugeGroup} {l : ℕ+} {T W K N : ℕ} {a f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {ε : ℝ}

variable {L : ℕ} {B : ℝ}

def seedBound (L : ℕ) (a : C(Configuration g l,ℂ)) (B : ℝ) :=
  ∀ i : Fin L, ∑ j : Fin L, moment (wilsonLaw g l β ν)
    (copiesAt z a i.val) (copiesAt z a j.val) ≤ B

theorem sum_seed (h : l.val = 2*T) (u : OnWalls T a) (d : seedBound ν β z L a B) :
    rp ν β (collect z L a) (collect z L a) ≤ (L:ℝ)*B := by
  rw [collect,rp_sum]
  have t (i : Fin L) : rp ν β (copiesAt z a i.val) (∑ j : Fin L, copiesAt z a j.val) ≤ B := by
    rw [rp,reflect_swap ν l β]
    change rp ν β (∑ j : Fin L, copiesAt z a j.val) (copiesAt z a i.val) ≤ B
    rw [rp_sum]
    have j := d i
    simp only [fun k => wall_rp ν β h (copies_wall z u k)] at j
    exact j
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)

theorem basic_seed (h : l.val = 2*T) (u : OnWalls T a)
    (d : (L:ℝ)*rp ν β a a ≤ B) : seedBound ν β z L a B := by
  intro i
  have t (j : Fin L) : moment (wilsonLaw g l β ν) (copiesAt z a i.val)
      (copiesAt z a j.val) ≤ rp ν β a a := by
    rw [wall_rp ν β h (copies_wall z u _)]
    have k := cross_at_most ν β h (in_half (copies_wall z u i.val))
      (in_half (copies_wall z u j.val))
    rw [copies_square,copies_square] at k
    linarith only [k]
  exact le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => t j)) (by simpa using d)

def sample (f a : C(Configuration g l,ℂ)) (i : ℕ) :=
  moment (wilsonLaw g l β ν) (moved f z) (copiesAt z a i)

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem sample_eq (h : l.val = 2*T) (u : OnWalls T a) (f : C(Configuration g l,ℂ)) :
    sample ν β z f a = observe ν β z f a :=
  funext fun i => wall_rp ν β h (copies_wall z u i) _

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.seedBound
#print axioms WilsonPublicCheck.SideMirror.sum_seed
#print axioms WilsonPublicCheck.SideMirror.basic_seed
#print axioms WilsonPublicCheck.SideMirror.sample
#print axioms WilsonPublicCheck.SideMirror.sample_eq
