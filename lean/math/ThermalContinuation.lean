import math.LinearContinuation

/-!
# Full-line continuation for time-dependent linear transport

Use finite-interval evolution in both directions. On each compact
overlap, continuity bounds the operator norm. As in AutonomousFlow,
uniqueness on overlaps glues the solutions without a global bound.
-/
namespace Theory.ThermalCircle.LinearFlow
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : ℝ → E →L[ℝ] E}

theorem interval (h : Continuous A) (x : E) {L : ℝ} (l : 0 < L) :
    ∃ y, y 0 = x ∧ ∀ t ∈ Ioo (-L) L, HasDerivAt y (A t (y t)) t := by
  obtain ⟨a,ha,da⟩ := LinearContinuation.solve l.le h.continuousOn x
  have hc : Continuous (fun t => -A (-t)) := (h.comp continuous_neg).neg
  obtain ⟨b,hb,db⟩ := LinearContinuation.solve l.le hc.continuousOn x
  let y (t : ℝ) := if 0 ≤ t then a t else b (-t)
  have r (t) (ht : 0 ≤ t) : y t = a t := ite_eq_left ht
  have s (t) (ht : t ≤ 0) : y t = b (-t) := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [y,ha,hb]
    exact ite_eq_right ht.not_ge
  have d (t) (ht : t ∈ Icc (-L) 0) :
      HasDerivAt (fun u => b (-u)) (A t (b (-t))) t := by
    simpa [Function.comp_def] using (db (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).scomp t
      (hasDerivAt_id' t).neg
  refine ⟨y,(r 0 le_rfl).trans ha,fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with ht'|rfl|ht'
  · rw [s t ht'.le]
    exact (d t ⟨ht.1.le,ht'.le⟩).congr_of_eventuallyEq
      ((gt_mem_nhds ht').mono fun u hu => s u (le_of_lt hu))
  · have m : HasDerivWithinAt y (A 0 (y 0)) (Iic 0) 0 := by
      rw [s 0 le_rfl]
      exact (d 0 ⟨by linarith,le_rfl⟩).hasDerivWithinAt.congr s (s 0 le_rfl)
    have n : HasDerivWithinAt y (A 0 (y 0)) (Ici 0) 0 := by
      rw [r 0 le_rfl]
      exact (da 0 ⟨le_rfl,l.le⟩).hasDerivWithinAt.congr r (r 0 le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using m.union n
  rw [r t ht'.le]
  exact (da t ⟨ht'.le,ht.2.le⟩).congr_of_eventuallyEq
    ((lt_mem_nhds ht').mono fun u hu => r u (le_of_lt hu))

omit [CompleteSpace E] in
theorem shared (h : Continuous A) {r : ℝ} (hr : 0 < r) {y z : ℝ → E}
    (fy : ∀ t ∈ Ioo (-r) r, HasDerivAt y (A t (y t)) t)
    (fz : ∀ t ∈ Ioo (-r) r, HasDerivAt z (A t (z t)) t) (e : y 0 = z 0) :
    EqOn y z (Ioo (-r) r) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn : ContinuousOn A (Icc (-r) r))
  have b (t : ℝ) (ht : t ∈ Ioo (-r) r) : LipschitzWith C.toNNReal (A t) := by
    apply (A t).lipschitzWith.weaken
    exact_mod_cast (hC t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal C)
  exact ODE_solution_unique_of_mem_Ioo (v:=fun t => A t) (s:=fun _ => univ)
    (fun t ht => (b t ht).lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr⟩)
    (fun t ht => ⟨fy t ht,mem_univ _⟩) (fun t ht => ⟨fz t ht,mem_univ _⟩) e

theorem complete (h : Continuous A) (x : E) :
    ∃! y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (A t (y t)) t := by
  choose z hz dz using fun L : ℝ => interval h x (show 0 < |L|+1 by positivity)
  let y : ℝ → E := fun t => z t t
  have match_at (L t : ℝ) (ht : t ∈ Ioo (-(|L|+1)) (|L|+1)) : y t = z L t := by
    let r := min (|t|+1) (|L|+1)
    have lr : 0 < r := by unfold r; positivity
    have ht' : t ∈ Ioo (-r) r := by
      rw [mem_Ioo,← abs_lt]
      exact lt_min (by linarith) (abs_lt.mpr ht)
    exact shared h lr
      (fun j hj => dz t j (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hj))
      (fun j hj => dz L j (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hj))
      ((hz t).trans (hz L).symm) ht'
  have dy (t) : HasDerivAt y (A t (y t)) t := by
    have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := abs_lt.mp (by linarith)
    rw [match_at t t ht]
    exact (dz t t ht).congr_of_eventuallyEq (isOpen_Ioo.eventually_mem ht |>.mono (match_at t))
  refine ⟨y,⟨hz 0,dy⟩,?_⟩
  rintro v ⟨hv,dv⟩
  funext t
  exact shared h (by positivity : 0 < |t|+1) (fun s _ => dv s) (fun s _ => dy s)
    (hv.trans (hz 0).symm) (abs_lt.mp (by linarith))

end
end Theory.ThermalCircle.LinearFlow
