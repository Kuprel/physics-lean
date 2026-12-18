import CheckMarker

/-!
# Translation and orientation of the conditional Wilson insertions

An integer translation in physical units aligns with every level
of the history. This lets us use the source at the origin for both
placements of a separated pair.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonResampling
namespace Blocking
open YM YM.RG YM.Lattice YM.Wilson Real
open scoped Classical

variable {G : Gauge} {c f : Side} (T : StepData c f)
attribute [local instance] prior_left prior_right

def place (S : YM.Schedule) (p m : ℕ) (x : Cover) : YM.Lattice.Site (S.side m p) :=
  wrap _ ((S.denominator m).val • x)

variable {A : History G} (h : A.Selected) (N p m : ℕ)

theorem place_next (A : History G) (x : Cover) :
    (A.levels.clock.op m p).ratio.embed (place A.S p m x) = place A.S p (m+1) x := by
  unfold place
  rw [Ratio.embed_wrap,smul_smul,YM.Schedule.denominator,PNat.mul_coe,mul_comm]
  rfl

def motion (G : Gauge) (s : Signed) (y : YM.Lattice.Site c) : C(Config G c,Config G c) :=
  ⟨pull s y,continuous_pull s y⟩

theorem push_pull (A : History G) (s : Signed) (y : YM.Lattice.Site (A.S.side m p))
    (F : C(Config G (A.S.side (m+1) p),ℝ)) (V) :
    let T := A.levels.clock.op m p
    let β := A.β N p (m+1)
    T.push β F (pull s y V) = T.push β (F.comp (motion G s (T.ratio.embed y))) V := by
  intro T β
  let t := T.ratio.embed y
  have u := prior_pull (G:=G) s t
  have i := StepData.push_slice (A.levels.transition_mass m p β) (pull s y V) F (int_cont _ F)
  have e := integral_map u.measurable.aemeasurable (u.map_eq.symm ▸ i.aestronglyMeasurable)
  rw [u.map_eq] at e
  unfold StepData.push
  refine e.trans ?_
  apply integral_congr_ae
  filter_upwards with U
  simp only [ContinuousMap.comp_apply,motion,ContinuousMap.coe_mk]
  rw [show T.density β (pull s t U) (pull s y V) = T.density β U V from
    (A.levels.blocks m p).symmetric β U V s y]

theorem weight_pull (b : m ≤ N) (s : Signed) (y : YM.Lattice.Site (A.S.side m p)) (V) :
    weight h N p m b (pull s y V) = weight h N p m b V := by
  induction b using Nat.decreasingInduction with
  | self =>
    change (A.rep N p N).eval (pull s y V) = (A.rep N p N).eval V
    rw [(h.starts N p).2,bare_pull]
  | of_succ m a ih =>
    let W := weight h N p (m+1) a
    let t := (A.levels.clock.op m p).ratio.embed y
    have j : W.comp (motion G s t) = W := ContinuousMap.ext (ih t)
    change (A.rep N p m).eval (pull s y V) = (A.rep N p m).eval V
    rw [(h.steps N p m a).1]
    exact (push_pull N p m A s y W V).trans (by rw [j]; rfl)

theorem average_pull (b : m < N) (s : Signed) (y : YM.Lattice.Site (A.S.side m p))
    (F : C(Config G (A.S.side (m+1) p),ℝ)) :
    let t := (A.levels.clock.op m p).ratio.embed y
    average h N p m b (F.comp (motion G s t)) = (average h N p m b F).comp (motion G s y) := by
  intro t
  let W := weight h N p (m+1) b
  have e : (W*F).comp (motion G s t) = W * F.comp (motion G s t) := by
    ext U
    simp only [ContinuousMap.comp_apply,ContinuousMap.mul_apply,motion,ContinuousMap.coe_mk,
      W,weight_pull]
  ext V
  change _ = average h N p m b F (pull s y V)
  apply mul_left_cancel₀ (weight_pos h N p m b.le V).ne'
  rw [weighted,← weight_pull h N p m b.le s y V,weighted,push_pull N p m A s y (W*F) V,e]

theorem coarse_pull (b : m ≤ N) (s : Signed) (x : Cover)
    (F : C(Config G (A.S.side N p),ℝ)) :
    (coarse h N p m b).op (F.comp (motion G s (place A.S p N x))) =
      ((coarse h N p m b).op F).comp (motion G s (place A.S p m x)) := by
  induction b using Nat.decreasingInduction with
  | self => rw [coarse_top,coarse_top]
  | of_succ m a ih =>
    rw [coarse_step h N p m a,coarse_step h N p m a,ih,← place_next p m A,average_pull]

section
variable {C : YM.Family G} (u : C.Makes) {d e : ℕ}
  (v : C.label d) (z : C.label e) (L R : ℂ →L[ℝ] ℝ) (x y : Cover)

abbrev atSite := localRead N p v L (place C.S p N x)

def transported (a : C.ref d ≤ m) (b : m ≤ N) :=
  (transferred u N p v L a b).comp (motion G 1 (place C.S p m x))

theorem placed_marker (a : C.ref d ≤ m) (b : m ≤ N) :
    (coarse u.wilson N p m b).op (atSite N p v L x) = transported N p m u v L x a b := by
  have t : atSite N p v L x =
      (localRead N p v L 0).comp (motion G 1 (place C.S p N x)) := by
    ext U
    simp only [atSite,localRead,ContinuousMap.coe_mk,ContinuousMap.comp_apply,motion,
      pull_one,C.translation,zero_add]
  have q : (coarse u.wilson N p m b).op (localRead N p v L 0) = transferred u N p v L a b :=
    ContinuousMap.ext (marker_quotient u N p v L a b)
  rw [t,coarse_pull,q,transported]

/-- There is one marker for each end, plus the conditional covariance
at every eliminated level. -/
theorem pair_split (a : C.ref d ≤ m) (t : C.ref e ≤ m) (b : m ≤ N) :
    (state u.wilson N p N le_rfl).variance.pair (atSite N p v L x) (atSite N p z R y) =
      (state u.wilson N p m b).variance.pair
        (transported N p m u v L x a b) (transported N p m u z R y t b) +
      ∑ i ∈ Finset.Ico m N, residue u.wilson N p (atSite N p v L x) (atSite N p z R y) i := by
  rw [covariance_split u.wilson N p m b,placed_marker N p m u v L x a b,
    placed_marker N p m u z R y t b]

end

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.weight_pull
#print axioms WilsonPublicCheck.Blocking.coarse_pull
#print axioms WilsonPublicCheck.Blocking.placed_marker
#print axioms WilsonPublicCheck.Blocking.pair_split
