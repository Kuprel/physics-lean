import math.DysonTerms

/-!
# Time-dependent linear evolution on real Banach spaces

Apply the time-ordered series to a vector. Compact-interval uniqueness
suffices for a global reversible evolution, with no skew-adjointness
condition. The generator can grow at infinity. This also covers the
first-order form of a second-order wave equation.
-/

namespace Theory.Dyson
noncomputable section
open Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ℝ → E →L[ℝ] E}

/-- Uniqueness needs no uniform bound over the real line. -/
theorem trajectory_unique (h : Continuous L) {x y : ℝ → E}
    (dx : ∀ t, HasDerivAt x (L t (x t)) t) (dy : ∀ t, HasDerivAt y (L t (y t)) t)
    {a : ℝ} (e : x a = y a) : x = y := by
  funext t
  let l := min a t - 1
  let r := max a t + 1
  have ha : a ∈ Ioo l r := by
    exact ⟨(sub_one_lt _).trans_le (min_le_left _ _),(le_max_left _ _).trans_lt (lt_add_one _)⟩
  have ht : t ∈ Ioo l r := by
    exact ⟨(sub_one_lt _).trans_le (min_le_right _ _),(le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn h.continuousOn
  have hk (s : ℝ) (hs : s ∈ Ioo l r) : ‖L s‖ ≤ (K.toNNReal : ℝ) :=
    (hK s (Ioo_subset_Icc_self hs)).trans (Real.le_coe_toNNReal _)
  exact ODE_solution_unique_of_mem_Ioo (v := fun u => L u) (s := fun _ => Set.univ)
    (K := K.toNNReal) (fun s hs =>
      ((L s).lipschitzWith.weaken (by exact_mod_cast hk s hs)).lipschitzOnWith)
    ha (fun s _ => ⟨dx s,mem_univ _⟩) (fun s _ => ⟨dy s,mem_univ _⟩) e ht

variable [CompleteSpace E] [Nontrivial E]

theorem trajectory (h : Continuous L) (a : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => U L a s x) (L t (U L a t x)) t := by
  simpa only [map_zero,add_zero,mul_apply_eq_comp] using
    (rate a h t).clm_apply (hasDerivAt_const t x)

/-- The operators compose even for nonmonotone time triples. -/
theorem transfer (h : Continuous L) (a b t : ℝ) :
    U L b t * U L a b = U L a t := by
  ext x
  exact congrFun (trajectory_unique h (trajectory h b (U L a b x)) (trajectory h a x)
    (a := b) (by rw [initial b h]; rfl)) t

theorem return_map (h : Continuous L) (a b : ℝ) :
    U L b a * U L a b = 1 := (transfer h a b a).trans (initial a h)

theorem solution (h : Continuous L) {x : ℝ → E}
    (dx : ∀ t, HasDerivAt x (L t (x t)) t) (a t : ℝ) :
    x t = U L a t (x a) :=
  congrFun (trajectory_unique h dx (trajectory h a _) (a := a)
    (by rw [initial a h]; rfl)) t

def timeUnit (h : Continuous L) (a t : ℝ) : (E →L[ℝ] E)ˣ :=
  ⟨U L a t,U L t a,return_map h t a,return_map h a t⟩

theorem reverse_rate (h : Continuous L) (a t : ℝ) :
    HasDerivAt (fun s => U L s t) (-(U L a t * L a)) a := by
  have d := (hasFDerivAt_ringInverse (𝕜 := ℝ) (timeUnit h t a)).comp_hasDerivAt a
    (rate t h a)
  have e : (fun s => U L s t) = Ring.inverse ∘ U L t := by
    funext s
    exact (Ring.inverse_unit (timeUnit h t s)).symm
  rw [e]
  apply d.congr_deriv
  change -(U L a t * (L a * U L t a) * U L a t) = _
  rw [mul_assoc, mul_assoc (L a),return_map h,mul_one]

theorem continuous_transfer (h : Continuous L) :
    Continuous (fun t : ℝ × ℝ => U L t.1 t.2) := by
  have hl : Continuous (fun s => U L s 0) :=
    continuous_iff_continuousAt.mpr fun t => (reverse_rate h t 0).continuousAt
  have hr : Continuous (U L 0) :=
    continuous_iff_continuousAt.mpr fun t => (rate 0 h t).continuousAt
  have he : (fun t : ℝ × ℝ => U L t.1 t.2) = fun t => U L 0 t.2 * U L t.1 0 :=
    funext fun t => (transfer h _ _ _).symm
  rw [he]
  exact (hr.comp continuous_snd).mul (hl.comp continuous_fst)

/-- Exact representation of a driven solution in the initial frame. -/
theorem forced (h : Continuous L) {f : ℝ → E} (hf : Continuous f)
    (a : ℝ) (x : E) :
    let y := fun t => U L a t (x + ∫ s in a..t, U L s a (f s))
    y a = x ∧ ∀ t, HasDerivAt y (L t (y t) + f t) t := by
  have hu : Continuous (fun s => U L s a) := by
    exact continuous_iff_continuousAt.mpr fun t => (reverse_rate h t a).continuousAt
  have hg := hu.clm_apply hf
  refine ⟨by simp [initial a h], fun t => ?_⟩
  have d := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have he : U L a t (U L t a (f t)) = f t := by
    rw [← mul_apply_eq_comp,return_map h]
    rfl
  simpa only [mul_apply_eq_comp,he] using
    (rate a h t).clm_apply (d.const_add x)

omit [CompleteSpace E] [Nontrivial E] in
theorem forced_unique (h : Continuous L) (f : ℝ → E) {x y : ℝ → E}
    (dx : ∀ t, HasDerivAt x (L t (x t) + f t) t)
    (dy : ∀ t, HasDerivAt y (L t (y t) + f t) t)
    {a : ℝ} (he : x a = y a) : x = y := by
  have d (t : ℝ) : HasDerivAt (x-y) (L t ((x-y) t)) t := by
    simpa only [Pi.sub_apply,map_sub,add_sub_add_right_eq_sub] using (dx t).sub (dy t)
  have z (t : ℝ) : HasDerivAt (0 : ℝ → E) (L t (0 : E)) t := by
    rw [map_zero]
    exact hasDerivAt_const t 0
  exact sub_eq_zero.mp (trajectory_unique h d z (a := a) (by simp [he]))

end
end Theory.Dyson
