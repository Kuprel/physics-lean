import math.LinearContinuation

/-!
# Global flow of a Lipschitz vector field on a Banach space
-/
namespace Theory.Autonomous
noncomputable section
open Set Metric Filter Topology LinearContinuation
open scoped NNReal ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {K : ℝ≥0}

/-- The radius can grow with the initial velocity, so the time step
is independent of the initial state even on a noncompact space. -/
theorem step (h : LipschitzWith K F) (a : ℝ) (x : E) :
    ∃ y, y a = x ∧ Solves (fun _ => F) y a (a+(K+1 : ℝ)⁻¹ / 2) := by
  let r := (K+1 : ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let t₀ : Icc (a-r) (a+r) := ⟨a,by constructor <;> linarith⟩
  have l : IsPicardLindelof (fun _ => F) t₀ x ‖F x‖₊ 0
      ((K+1) * ‖F x‖₊) K := by
    constructor
    · intro _ _
      exact h.lipschitzOnWith
    · intro _ _
      exact continuousOn_const
    · intro _ _ y hy
      have b := (h.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall.mp hy) K.coe_nonneg)
      push_cast at b ⊢
      rw [dist_eq_norm] at b
      linarith [norm_sub_norm_le (F y) (F x)]
    simp only [t₀,add_sub_cancel_left,sub_sub_cancel,max_self]
    push_cast
    unfold r
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨y,hy,dy⟩ := l.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨y,hy,fun t ht => ?_⟩
  have h' : t ∈ Ioo (a-r) (a+r) := by
    change t ∈ Icc a (a+r/2) at ht
    constructor <;> linarith [ht.1,ht.2]
  exact (dy t (Ioo_subset_Icc_self h')).hasDerivAt (Icc_mem_nhds h'.1 h'.2)

theorem finite (h : LipschitzWith K F) (x : E) (L : ℝ) :
    ∃ y, y 0 = x ∧ Solves (fun _ => F) y 0 L := by
  let δ := (K+1 : ℝ)⁻¹/2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (L / δ)
  obtain ⟨y,hy,dy⟩ := march hd (step h) x n
  exact ⟨y,hy,fun t ht => dy t
    ⟨ht.1,ht.2.trans ((div_le_iff₀ hd).mp (by linarith))⟩⟩

theorem interval (h : LipschitzWith K F) (x : E) {L : ℝ} (l : 0 < L) :
    ∃ y, y 0 = x ∧ ∀ t ∈ Ioo (-L) L, HasDerivAt y (F (y t)) t := by
  obtain ⟨a,ha,da⟩ := finite h x L
  obtain ⟨b,hb,db⟩ := finite h.neg x L
  let y (t : ℝ) := if 0 ≤ t then a t else b (-t)
  have r (t) (ht : 0 ≤ t) : y t = a t := ite_eq_left ht
  have s (t) (ht : t ≤ 0) : y t = b (-t) := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [y,ha,hb]
    exact ite_eq_right ht.not_ge
  have d (t) (ht : t ∈ Icc (-L) 0) :
      HasDerivAt (fun u => b (-u)) (F (b (-t))) t := by
    simpa [Function.comp_def] using (db (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).scomp t
      (hasDerivAt_id' t).neg
  refine ⟨y,(r 0 le_rfl).trans ha,fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with ht'|rfl|ht'
  · rw [s t ht'.le]
    exact (d t ⟨ht.1.le,ht'.le⟩).congr_of_eventuallyEq
      ((gt_mem_nhds ht').mono fun u hu => s u (le_of_lt hu))
  · have m : HasDerivWithinAt y (F (y 0)) (Iic 0) 0 := by
      rw [s 0 le_rfl]
      exact (d 0 ⟨by linarith,le_rfl⟩).hasDerivWithinAt.congr s (s 0 le_rfl)
    have n : HasDerivWithinAt y (F (y 0)) (Ici 0) 0 := by
      rw [r 0 le_rfl]
      exact (da 0 ⟨le_rfl,l.le⟩).hasDerivWithinAt.congr r (r 0 le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using m.union n
  rw [r t ht'.le]
  exact (da t ⟨ht'.le,ht.2.le⟩).congr_of_eventuallyEq
    ((lt_mem_nhds ht').mono fun u hu => r u (le_of_lt hu))

theorem complete (h : LipschitzWith K F) (x : E) :
    ∃! y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (F (y t)) t := by
  choose z hz dz using fun L : ℝ => interval h x (show 0 < |L|+1 by positivity)
  let y : ℝ → E := fun t => z t t
  have match_at (L t : ℝ) (ht : t ∈ Ioo (-(|L|+1)) (|L|+1)) : y t = z L t := by
    let r := min (|t|+1) (|L|+1)
    have lr : 0 < r := by unfold r; positivity
    have ht' : t ∈ Ioo (-r) r := by
      rw [mem_Ioo,← abs_lt]
      exact lt_min (by linarith) (abs_lt.mpr ht)
    exact ODE_solution_unique_of_mem_Ioo (v:=fun _ => F) (s:=fun _ => univ)
      (fun _ _ => h.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,lr⟩)
      (fun j hj => ⟨dz t j (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
        (min_le_left _ _) hj),mem_univ _⟩)
      (fun j hj => ⟨dz L j (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
        (min_le_right _ _) hj),mem_univ _⟩) ((hz t).trans (hz L).symm) ht'
  have dy (t) : HasDerivAt y (F (y t)) t := by
    have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := abs_lt.mp (by linarith)
    rw [match_at t t ht]
    exact (dz t t ht).congr_of_eventuallyEq (isOpen_Ioo.eventually_mem ht |>.mono (match_at t))
  refine ⟨y,⟨hz 0,dy⟩,?_⟩
  rintro v ⟨hv,dv⟩
  exact ODE_solution_unique_univ (v:=fun _ => F) (s:=fun _ => univ)
    (fun _ => h.lipschitzOnWith) (fun t => ⟨dv t,mem_univ _⟩)
    (fun t => ⟨dy t,mem_univ _⟩) (hv.trans (hz 0).symm)


end
end Theory.Autonomous
