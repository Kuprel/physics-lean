import CheckWard

/-!
# Translating the negative-time cluster of a reflected product
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

open WilsonShell WilsonFlux
open scoped ContDiff

def past (w : Raw C) := Finset.univ.filter (fun i => time (sites w i) < 0)

theorem mem_past {i : Fin w.length} : i ∈ past w ↔ time (sites w i) < 0 := by
  simp [past]

def transfer (t : ℝ) (w : Raw C) : Raw C :=
  w.map fun z => (if time z.1 < 0 then z.1 + along t else z.1,z.2)

theorem past_ne {x : Spacetime} (hx : 0 > time x) (m : x ∈ w.map Prod.fst) :
    (past w).Nonempty := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

theorem transfer_eq (t : ℝ) (w : Raw C) :
    read T none (transfer t w) = T.correlation none (marks T w)
      (WithLp.toLp 2 (sites w) + t • velocity (past w) (axis timeAxis)) := by
  let loc := WithLp.toLp 2 (sites w) + t • velocity (past w) (axis timeAxis)
  have e : transfer t w = List.ofFn (fun i => (loc i,(w.get i).2)) := by
    unfold transfer
    conv_lhs => rw [← List.ofFn_get w]
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    apply Prod.ext
    · simp only [loc,PiLp.add_apply,PiLp.smul_apply,velocity_at,mem_past,sites,comp_apply]
      by_cases p : time (w.get i).1 < 0 <;> simp only [ite_eq_left,ite_false,p,EuclideanData.along_eq,smul_zero,add_zero]
    · rfl
  rw [e]
  exact read_ofFn _ _ _

theorem transfer_split (t L : ℝ) (d : 0 ≤ L) (f : w ∈ Future C) (D : WilsonData B C) :
    transfer t (reflected D w ++ shift L w) = shift t (reflected D w) ++ shift L w := by
  rw [transfer,List.map_append]
  congr 1
  · apply List.map_congr_left
    intro z hz
    have b : z.1 ∈ (reflected D w).map Prod.fst := List.mem_map_of_mem hz
    rw [reflected_points] at b
    obtain ⟨y,hy,e⟩ := List.mem_map.mp b
    have j : time z.1 < 0 := by
      rw [← e,flip_time]
      exact neg_lt_zero.mpr (f.2 y (List.mem_reverse.mp hy))
    exact Prod.ext (ite_eq_left j) rfl
  · conv_rhs => rw [← List.map_id (shift L w)]
    exact List.map_congr_left fun z hz => Prod.ext
      (ite_eq_right (not_lt.mpr ((shift_future f d).2 _ (List.mem_map_of_mem hz)).le)) rfl

def joined (D : WilsonData B C) (w : Raw C) (L : ℝ) := reflected D w ++ shift L w

theorem reflected_neg (D : WilsonData B C) (a : w ∈ Future C) {x : Spacetime}
    (h : x ∈ (reflected D w).map Prod.fst) : time x < 0 := by
  rw [reflected_points] at h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  rw [flip_time]
  exact neg_lt_zero.mpr (a.2 y (List.mem_reverse.mp hy))

theorem past_joined (D : WilsonData B C) (f : w ∈ Future C) (a : w ≠ []) (L : ℝ) :
    (past (joined D w L)).Nonempty := by
  obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil w a
  have d : flip y.1 ∈ (reflected D w).map Prod.fst := by
    rw [reflected_points]
    exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_map_of_mem h))
  apply past_ne (reflected_neg D f d)
  rw [joined,List.map_append]
  exact List.mem_append_left _ d

theorem joined_patch (D : WilsonData B C) (f : w ∈ Future C) {R L : ℝ}
    (h : Inside R (reflected D w)) (l : 0 < L) (p : R < L/16) :
    Patch (sites (joined D w L)) (past (joined D w L)) (cutoff L) := by
  have j (i : Fin (joined D w L).length) : sites (joined D w L) i ∈
      (reflected D w).map Prod.fst ++ (shift L w).map Prod.fst := by
    rw [← List.map_append]
    exact List.mem_map_of_mem (List.get_mem _ i)
  apply cutoff_patch l
  · intro i hi
    have k := mem_past.mp hi
    rcases List.mem_append.mp (j i) with x|x
    · obtain ⟨z,hz,e⟩ := List.mem_map.mp x
      rw [← e]
      exact (h z hz).trans_lt p
    exact (k.not_ge ((shift_future f l.le).2 _ x).le).elim
  intro i hi
  rcases List.mem_append.mp (j i) with x|x
  · exact (hi (mem_past.mpr (reflected_neg D f x))).elim
  rw [shifted_points] at x
  obtain ⟨y,hy,e⟩ := List.mem_map.mp x
  rw [← e]
  apply lt_of_lt_of_le _ ((le_abs_self _).trans (time_norm _))
  rw [shift_time]
  linarith [f.2 y hy]

theorem radius_exists (u w : Raw C) : ∃ R : ℝ, 0 ≤ R ∧ Inside R u ∧ Inside R w := by
  obtain ⟨A,b⟩ := ((List.finite_toSet (u++w)).image (fun z => ‖z.1‖)).bddAbove
  refine ⟨max A 0,le_max_right _ _,fun z hz => ?_,fun z hz => ?_⟩
  · exact le_max_of_le_left (b (mem_image_of_mem _ (List.mem_append_left _ hz)))
  exact le_max_of_le_left (b (mem_image_of_mem _ (List.mem_append_right _ hz)))

theorem spread_exists (g' : Good w) : ∃ c : ℝ, 0 < c ∧ Spread c w := by
  have d : ∀ᶠ c : ℝ in 𝓝[>] 0, Spread c w := by
    simp only [Spread,List.pairwise_iff_get]
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases k : i < j
    · have a : 0 < ‖(w.get i).1 - (w.get j).1‖ :=
        norm_sub_pos_iff.mpr ((good_sites.mp g').ne k.ne)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a)] with c hc
      exact fun _ => le_of_lt hc
    exact Eventually.of_forall fun _ u => (k u).elim
  have q : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  exact (q.and d).exists

namespace EuclideanData
open WilsonHankel WilsonForms WilsonForms.Combo Mirror

attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable (E : EuclideanData T)

theorem shifted_eq (f : w ∈ Future C) {L s : ℝ} (l : 0 ≤ L) (b : 0 ≤ s) :
    (read T none (transfer (L-s) (joined E.lattice w L))).re =
      tracePair E.lattice T w s := by
  have j := disjoint_halves E.lattice f (shift_future f b)
  rw [joined,transfer_split _ L l f,tracePair,kernel,
    ← stationary_time E.lattice E.readings j (L-s),shift_append,shift_shift,
    show s+(L-s) = L by ring]

end EuclideanData

end Reflected

end
end WilsonPublicCheck
