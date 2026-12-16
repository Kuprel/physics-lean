import FromAxioms.RecordCuts

/-!
# Integer capacity, finite travel speed and a closed expanding space

For a graph of spacetime events, all links can be used at their stated
capacities. Event order already accounts for travel and waiting times.
Consequently the combinatorial theorem needs no extra latency penalty.
A finite speed does restrict which cuts can have outgoing edges.
-/

namespace FromAxioms.Records
noncomputable section
open Finset
open scoped Classical
variable {V E B : Type*} [Fintype V] [Fintype E] [Fintype B]
namespace Network

variable (G : Network V E B) (cap : E → ℕ)

/-- Replace link e by cap e binary slots with the same endpoints. -/
def slots : Network V (Σ e, Fin (cap e)) B where
  src e := G.src e.1
  dst e := G.dst e.1
  origin := G.origin
  observer := G.observer
  rank := G.rank
  later e := G.later e.1

omit [Fintype V] [Fintype B] in
theorem capacity (S : Finset V) :
    ((G.slots cap).leaving S).card = ∑ e ∈ G.leaving S, cap e := by
  unfold leaving
  rw [card_filter,Fintype.sum_sigma,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : G.src e ∈ S ∧ G.dst e ∉ S <;> simp [slots,h]

def CutCondition := ∀ S : Finset V, G.observer ∉ S →
  (G.initial S).card ≤ ∑ e ∈ G.leaving S, cap e

theorem readout_iff : (G.slots cap).Readable ↔ G.CutCondition cap := by
  rw [jointly_accessible_records,Cuts,CutCondition]
  simp_rw [capacity]
  rfl

/-- Travel times may be shorter than the elapsed time between the two
events. The difference represents waiting. -/
structure Causal (δ : V → V → ℝ) (t : V → ℝ) (speed : ℝ) (travel : E → ℝ) : Prop where
  finite_speed : 0 ≤ speed
  nonneg : ∀ e, 0 ≤ travel e
  on_time : ∀ e, travel e ≤ t (G.dst e) - t (G.src e)
  speed_limit : ∀ e, δ (G.src e) (G.dst e) ≤ speed * travel e

/-- A cut closed under all future transmissions has zero outgoing capacity. -/
theorem horizon {δ : V → V → ℝ} {t : V → ℝ} {c : ℝ} {travel : E → ℝ}
    (h : G.Causal δ t c travel) (hz : ∀ x, δ x x = 0)
    (ht : ∀ x y z, δ x z ≤ δ x y + δ y z) (hc : G.CutCondition cap) (b : B) :
    δ (G.origin b) G.observer ≤ c * (t G.observer - t (G.origin b)) := by
  let v := G.origin b
  let S := univ.filter fun w => δ v w ≤ c * (t w - t v)
  by_contra ho
  have hn : G.observer ∉ S := fun hs => ho (mem_filter.mp hs).2
  have he : G.leaving S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e hmem
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hmem
    apply hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,(ht v (G.src e) (G.dst e)).trans ?_⟩
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (h.speed_limit e).trans (mul_le_mul_of_nonneg_left (h.on_time e) h.finite_speed)
    linarith
  have hi : 0 < (G.initial S).card := by
    apply card_pos.mpr
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by
      change δ v v ≤ c * (t v - t v)
      rw [hz,sub_self,mul_zero]⟩⟩⟩
  have := hc S hn
  rw [he,sum_empty] at this
  exact hi.not_ge this

end Network


/-!
## An expanding three-sphere

Use the closed FLRW metric with unit spatial three-sphere, light speed
one and scale factor (1+t)² for t ≥ 0. Spatial distances below are round
angles. Conformal time has derivative 1/a(t), so unit speed in conformal
time is the causal bound on the angle traversed by a signal.

Two antipodal records on the equator lie inside the same ball of angular
radius 2π/3 about the north pole. They cannot both reach any observer:
even from t = 0 the remaining conformal time is less than π/2.

For the distinction between spatial regions and causal access see
Bousso, The holographic principle, arXiv:hep-th/0203101, section IV.
-/
namespace Closed
open InnerProductGeometry Real
abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Point := {x : Space // ‖x‖ = 1}

def scale (t : ℝ) := (1+t)^2
def clock (t : ℝ) := t/(1+t)

theorem expanding : StrictMonoOn scale (Set.Ici 0) := by
  intro s hs t _ h
  change 0 ≤ s at hs
  unfold scale
  gcongr

theorem conformal {t : ℝ} (ht : 0 ≤ t) : HasDerivAt clock (1 / scale t) t := by
  have h := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) (by
    dsimp
    positivity)
  simpa [scale] using! h

theorem remaining {t : ℝ} (ht : 0 ≤ t) : 0 ≤ clock t ∧ clock t < 1 := by
  unfold clock
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

def pole : Point := ⟨EuclideanSpace.single 0 1,by simp⟩
def east : Point := ⟨EuclideanSpace.single 1 1,by simp⟩
def west : Point := ⟨-east.val,by rw [norm_neg,east.property]⟩

def ball (x : Point) (r : ℝ) := {y : Point | angle x.val y.val < r}

theorem inside : east ∈ ball pole (2*π/3) ∧ west ∈ ball pole (2*π/3) := by
  have ha : angle pole.val east.val = π/2 := by
    rw [← inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [pole,east,EuclideanSpace.inner_single_left]
  change angle pole.val east.val < _ ∧ angle pole.val (-east.val) < _
  rw [angle_neg_right,ha]
  constructor <;> linarith [pi_gt_three]

theorem antipodal : angle east.val west.val = π := by
  have hn : east.val ≠ 0 := norm_ne_zero_iff.mp (by rw [east.property];norm_num)
  change angle east.val (-east.val) = _
  rw [angle_neg_right,angle_self hn,sub_zero]

/-- Arbitrary choice of observer, intermediate events and capacities. -/
theorem obstruction (G : Network V E B) (cap : E → ℕ)
    (x : V → Point) (t : V → ℝ) (travel : E → ℝ) (ht : ∀ v, 0 ≤ t v)
    (hc : G.Causal (fun i j => angle (x i).val (x j).val) (clock ∘ t) 1 travel)
    (b d : B) (hb : x (G.origin b) = east) (hd : x (G.origin d) = west) :
    ¬ G.CutCondition cap := by
  intro h
  have hz (i : V) : angle (x i).val (x i).val = 0 :=
    angle_self (norm_ne_zero_iff.mp (by rw [(x i).property];norm_num))
  have he (i : B) : angle (x (G.origin i)).val (x G.observer).val < 1 := by
    have hl := G.horizon cap hc hz (fun _ _ _ => angle_le_angle_add_angle _ _ _) h i
    simp only [Function.comp_apply,one_mul] at hl
    linarith [(remaining (ht G.observer)).2,(remaining (ht (G.origin i))).1]
  have h₁ := he b
  have h₂ := he d
  rw [hb] at h₁
  rw [hd,angle_comm] at h₂
  linarith [angle_le_angle_add_angle east.val (x G.observer).val west.val,antipodal,pi_gt_three]

end Closed


namespace Closed
open InnerProductGeometry Real

/-- Two records, each with a direct link to its own later location. -/
def exampleGraph : Network (Bool × Bool) Bool Bool where
  src b := (b,false)
  dst b := (b,true)
  origin b := (b,false)
  observer := (true,true)
  rank v := if v.2 then 1 else 0
  later _ := by simp

def position (v : Bool × Bool) := if v.1 then east else west
def cosmic (v : Bool × Bool) : ℝ := if v.2 then 1 else 0

theorem causal_example :
    exampleGraph.Causal (fun i j => angle (position i).val (position j).val)
      (clock ∘ cosmic) 1 (fun _ => 1/2) := by
  refine ⟨zero_le_one,fun _ => by norm_num,fun _ => ?_,fun e => ?_⟩
  · norm_num [exampleGraph,clock,cosmic]
  · have h : (position (e,false)).val ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(position _).property];norm_num)
    change angle (position (e,false)).val (position (e,false)).val ≤ _
    rw [angle_self h]
    norm_num

/-- The graph is causal and both bits start in the same spatial ball
at t = 0. Increasing either link capacity can never restore joint access. -/
theorem ball_counterexample (cap : Bool → ℕ) :
    (∀ b, cosmic (exampleGraph.origin b) = 0 ∧
      position (exampleGraph.origin b) ∈ ball pole (2*π/3)) ∧
    ¬ exampleGraph.CutCondition cap ∧ ¬ (exampleGraph.slots cap).Readable := by
  have h := obstruction exampleGraph cap position cosmic _ (fun v => by
    unfold cosmic
    split <;> norm_num) causal_example true false rfl rfl
  refine ⟨?_,h,mt (exampleGraph.readout_iff cap).mp h⟩
  intro b
  cases b
  · exact ⟨rfl,inside.2⟩
  · exact ⟨rfl,inside.1⟩

end Closed


end
end FromAxioms.Records
