import math.EventSpanPacket
import math.EventSparseTrigger

/-!
# A local sufficient condition for unambiguous long gates

A bound on the total deficit plus the receiver's orbital rate
in photon units guarantees a usable branch. With one common
source radius this strict condition persists at nearby stations.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

def share (U : Factor G) (s r : ℝ) :=
  U.accumulation s r/(2*π)+√(G.A (r^2))/√(G.A G.p)

theorem share_eq (U : Factor G) (F : Flash G) :
    share U F.s F.o = missing U F + 1/spinRatio F := by
  rw [share,spinRatio,one_div,inv_div]
  rfl

theorem share_cont (U : Factor G) (F : Flash G) : ContinuousAt (share U F.s) F.o := by
  have x := U.accumulates F.inner (F.inner.trans F.span)
  have k := (G.second _ (G.hp.trans F.above).le).continuousAt
  change ContinuousAt G.A (F.o^2) at k
  have y : ContinuousAt (fun r : ℝ => G.A (r^2)) F.o :=
    k.comp (f:=fun r : ℝ => r^2) (x:=F.o) (continuousAt_id.pow 2)
  exact (x.continuousAt.div_const _).add (y.sqrt.div_const _)

theorem eligible (h : Recorded p U F 0) (d : share U F.s F.o < 1) :
    Eligible p F := by
  have m := zero_lt_one.trans (faster F)
  rw [share_eq,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ m] at d
  have a : 0 < firstTurn p := h.portion_pos 0
  have v : firstTurn p < 1/2 := h.half 0
  have b : 1 < (1+spinRatio F)*(spinRatio F*firstTurn p) := by
    linarith only [d,mul_lt_mul_of_pos_right (Sparse.initial h) m]
  have y : ContinuousAt (fun t => (1+t)*(t*firstTurn p)) (spinRatio F) := by fun_prop
  have w : ∀ᶠ t in 𝓝[<] (spinRatio F), 0 < t ∧ 1 < (1+t)*(t*firstTurn p) :=
    ((eventually_gt_nhds m).and (y.tendsto.eventually_const_lt b)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,k,z,l⟩ := (eventually_mem_nhdsWithin.and w).exists
  refine ⟨t,z,k,?_⟩
  rw [branch,cap,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [l,a,v,sq_nonneg (t*firstTurn p)]

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
