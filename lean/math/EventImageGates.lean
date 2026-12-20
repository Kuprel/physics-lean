import math.EventImageRows
import math.EventGateRatio
import math.EventSpanFrame

/-!
# Equality of the raw probabilities

Any two selected arrivals define a gate with the same duration in
the two models. Its normal probabilities depend on the lapse and
the duration. This includes a long run of many cycles.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

open Orbital Optics JacobiEvolution Coupled AxisSurvey

variable {G : Exterior} {U V : Factor G} {F : Flash G}

theorem gate (a : U.small F) (b : V.small F) {Q Q' : Mat}
    (u : Normal.Aligned Q) (v : Normal.Aligned Q') {t t' : ℝ} (e : t = t') :
    Normal.gatePair (U.site F a) Q t = Normal.gatePair (V.site F b) Q' t' := by
  subst t'
  have m := Normal.positive_pair (U.site F a) Q t
  have n := Normal.positive_pair (V.site F b) Q' t
  have z : Relational.cost (Normal.gatePair (U.site F a) Q t).1 =
      Relational.cost (Normal.gatePair (V.site F b) Q' t).1 := by
    rw [Normal.cost_at _ u,Normal.cost_at _ v,U.vertical,V.vertical]
  rw [Relational.cost,Relational.cost,div_left_inj' pi_pos.ne',neg_inj] at z
  have x := congrArg exp z
  rw [exp_log m.1,exp_log n.1] at x
  have y : Normal.ratio (Normal.gatePair (U.site F a) Q t) =
      Normal.ratio (Normal.gatePair (V.site F b) Q' t) := by
    rw [Normal.ratio_eq m,Normal.ratio_eq n,Normal.cosine_at _ u,Normal.cosine_at _ v,
      U.vertical,V.vertical]
  rw [Normal.ratio,Normal.ratio,x,div_left_inj' n.1.ne'] at y
  exact Prod.ext x y

def elapsed (U : Factor G) (S T : Shot G) (b c : Bool) :=
  S.flash.clock*((T.receiver U c).arrival T.offset - (S.receiver U b).arrival S.offset)

theorem between {S T : Shot G} (s : S.Same U V) (t : T.Same U V)
    (w : T.flash = S.flash) (a : U.small S.flash) (b : V.small T.flash)
    (i j : Bool) {Q Q' : Mat} (u : Normal.Aligned Q) (v : Normal.Aligned Q') :
    Normal.gatePair (U.site S.flash a) Q (elapsed U S T i j) =
      Normal.gatePair (V.site T.flash b) Q' (elapsed V S T i j) := by
  have p : elapsed U S T i j = elapsed V S T i j := by
    rw [elapsed,elapsed,(t.2 j).2.2,(s.2 i).2.2]
  cases S
  cases T
  simp only at w
  subst_vars
  exact gate a b u v p

def imageAt (F : Flash G) (i : ℕ) : Shot G := ⟨F,lap 0 i,lap_nonneg le_rfl _⟩

def Through (U V : Factor G) (F : Flash G) (j : ℕ) :=
  ∀ i ≤ j+1, (imageAt F i).Same U V

namespace Through

variable {j : ℕ} (h : Through U V F j)
include h

theorem arrival {i : ℕ} (p : i ≤ j+1) :
    (V.counter F).arrival (lap 0 i) = (U.counter F).arrival (lap 0 i) :=
  ((h i p).2 false).2.2

theorem gap {i : ℕ} (p : i ≤ j) :
    V.against F (2*π) i = U.against F (2*π) i := by
  rw [Factor.against,Factor.against,sub_self,Receiver.gap,Receiver.gap,h.arrival (Nat.succ_le_succ p),
    h.arrival (p.trans (Nat.le_succ _))]

theorem sum {i : ℕ} (p : i ≤ j+1) :
    Span.accumulated V F i = Span.accumulated U F i :=
  Finset.sum_congr rfl (fun _ a => h.gap (Nat.le_of_lt_succ ((Finset.mem_range.mp a).trans_le p)))

theorem long {i : ℕ} {z : Normal.PairRead} (v : V.small F) (p : i ≤ j+1)
    (k : Span.Observed z U F i) : Span.Observed z V F i := by
  obtain ⟨a,Q,u,rfl⟩ := k
  refine ⟨v,Q,u,?_⟩
  rw [Span.read,Span.read]
  exact gate a v u u (h.sum p).symm

end Through

end
end Theory.EventGeometry.Spherical.Radial.Perturb
