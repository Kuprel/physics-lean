import Mathlib
import math.Irreducible

/-!
# Integration by parts along flows, and a lower bound for variances

A flow moves the points of a compact space Ω. A measure P on Ω need not be invariant. It has the
score f along the flow when ∫ F' dP = ∫ F f dP for every function F with derivative F' along the
flow (`Score`). When a move by the time t changes P only by the density exp(U(x) - U(φ_t x)), the
score is the derivative of U along the flow (`score_of_move`).

`score_bound` is the inequality of Cramér and Rao for a finite sequence of flows. The scores of
different flows are orthogonal when the score of a later flow does not change along an earlier
one. Then the mean square of their sum is the sum of the mean second derivatives of U.
-/

set_option autoImplicit false

namespace Theory.WilsonScore
open Filter Topology MeasureTheory
noncomputable section

section
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {P : Measure Ω}

/-- The function f is the score of P along the flow φ. -/
structure Score (P : Measure Ω) (φ : ℝ → Ω → Ω) (f : Ω → ℝ) : Prop where
  cont : Continuous f
  parts : ∀ F F' : Ω → ℝ, Continuous F → Continuous F' →
    (∀ x, HasDerivAt (fun t => F (φ t x)) (F' x) 0) → ∫ x, F' x ∂P = ∫ x, F x * f x ∂P

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem compact_bound {f : Ω → ℝ} (h : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun x => ?_⟩
  have := hM x (Set.mem_univ x)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

variable [IsFiniteMeasure P]

theorem compact_int {f : Ω → ℝ} (h : Continuous f) : Integrable f P :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Integration by parts.** A move by the time t changes P by the density exp(U - U ∘ φ_t). So
the score of P is the derivative u of U along the flow. -/
theorem score_of_move {φ : ℝ → Ω → Ω} {U u : Ω → ℝ} (zero : ∀ x, φ 0 x = x)
    (add : ∀ s t x, φ (s + t) x = φ t (φ s x)) (cφ : ∀ t, Continuous (φ t))
    (cU : Continuous U) (cu : Continuous u)
    (dU : ∀ x, HasDerivAt (fun t => U (φ t x)) (u x) 0)
    (inv : ∀ t (F : Ω → ℝ), Continuous F →
      ∫ x, F (φ t x) * Real.exp (U x - U (φ t x)) ∂P = ∫ x, F x ∂P) : Score P φ u := by
  refine ⟨cu,fun F F' cF cF' dF => ?_⟩
  obtain ⟨M1,m1,b1⟩ := compact_bound (cF'.sub (cF.mul cu))
  obtain ⟨M2,m2,b2⟩ := compact_bound cU
  -- the derivative at every time
  have move {V v : Ω → ℝ} (d : ∀ x, HasDerivAt (fun t => V (φ t x)) (v x) 0) (t : ℝ) (x : Ω) :
      HasDerivAt (fun s => V (φ s x)) (v (φ t x)) t := by
    have a := d (φ t x)
    rw [← sub_self t] at a
    refine (a.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change V (φ s x) = V (φ (s - t) (φ t x))
    rw [← add,add_sub_cancel]
  let G (t : ℝ) (x : Ω) : ℝ := F (φ t x) * Real.exp (U x - U (φ t x))
  let G' (t : ℝ) (x : Ω) : ℝ :=
    (F' (φ t x) - F (φ t x) * u (φ t x)) * Real.exp (U x - U (φ t x))
  have cG (t : ℝ) : Continuous (G t) := by
    have := cφ t
    fun_prop
  have cG' (t : ℝ) : Continuous (G' t) := by
    have := cφ t
    fun_prop
  have dG (t : ℝ) (x : Ω) : HasDerivAt (fun s => G s x) (G' t x) t := by
    have a := (move dF t x).mul ((move dU t x).const_sub (U x)).exp
    refine a.congr_deriv ?_
    simp only [G']
    ring
  have k := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := G) (F' := G')
    (x₀ := 0) (bound := fun _ => M1 * Real.exp (2 * M2)) univ_mem
    (Eventually.of_forall fun t => (cG t).aestronglyMeasurable) (compact_int (cG 0))
    (cG' 0).aestronglyMeasurable (Eventually.of_forall fun x t _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (b1 (φ t x)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le m1
      have p := (abs_le.mp (b2 x)).2
      have q := (abs_le.mp (b2 (φ t x))).1
      linarith only [p,q]) (integrable_const _)
    (Eventually.of_forall fun x t _ => dG t x)
  have c : (fun t => ∫ x, G t x ∂P) = fun _ => ∫ x, F x ∂P := funext fun t => inv t F cF
  have z := k.2
  rw [c] at z
  have e := z.unique (hasDerivAt_const (0:ℝ) (∫ x, F x ∂P))
  simp only [G',zero,sub_self,Real.exp_zero,mul_one] at e
  rwa [integral_sub (compact_int cF') (compact_int (f := fun x => F x * u x) (cF.mul cu)),
    sub_eq_zero] at e

/-- The inequality of Cauchy and Schwarz for a finite sum of integrals. -/
theorem cauchy_sum {K : Type} [Fintype K] {f g : K → Ω → ℝ} (hf : ∀ k, Continuous (f k))
    (hg : ∀ k, Continuous (g k)) : (∑ k, ∫ x, g k x * f k x ∂P)^2 ≤
      (∑ k, ∫ x, f k x^2 ∂P) * ∑ k, ∫ x, g k x^2 ∂P := by
  have e (t : ℝ) (k : K) : ∫ x, (t * f k x + g k x)^2 ∂P = (∫ x, f k x^2 ∂P) * (t * t) +
      2 * (∫ x, g k x * f k x ∂P) * t + ∫ x, g k x^2 ∂P := by
    have := hf k
    have := hg k
    have p (x : Ω) : (t * f k x + g k x)^2 =
        t^2 * f k x^2 + 2*t * (g k x * f k x) + g k x^2 := by ring
    simp only [p]
    rw [integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
      integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),integral_const_mul,
      integral_const_mul]
    ring
  have d := discrim_le_zero (a := ∑ k, ∫ x, f k x^2 ∂P)
    (b := 2 * ∑ k, ∫ x, g k x * f k x ∂P) (c := ∑ k, ∫ x, g k x^2 ∂P) fun t => by
      have s : 0 ≤ ∑ k, ∫ x, (t * f k x + g k x)^2 ∂P :=
        Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
      simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at s
      exact s
  unfold discrim at d
  linarith only [d]

/-- **A lower bound for variances.** The flows are numbered by j ∈ s and k ∈ K. The score of the
flow (i,k) does not change along the flows (j,k) with j < i, and it has the derivative c i k along
its own flow. All flows with the same k change the observable g k in the same way. -/
theorem score_bound {K : Type} [Fintype K] (s : Finset ℕ) {φ : ℕ → K → ℝ → Ω → Ω}
    {f c : ℕ → K → Ω → ℝ} (score : ∀ j ∈ s, ∀ k, Score P (φ j k) (f j k))
    (cc : ∀ j ∈ s, ∀ k, Continuous (c j k))
    (own : ∀ j ∈ s, ∀ k x, HasDerivAt (fun t => f j k (φ j k t x)) (c j k x) 0)
    (later : ∀ i ∈ s, ∀ j ∈ s, j < i → ∀ k t x, f i k (φ j k t x) = f i k x)
    {g g' : K → Ω → ℝ} (cg : ∀ k, Continuous (g k)) (cg' : ∀ k, Continuous (g' k))
    (dg : ∀ j ∈ s, ∀ k x, HasDerivAt (fun t => g k (φ j k t x)) (g' k x) 0) :
    (s.card * ∑ k, ∫ x, g' k x ∂P)^2 ≤
      (∑ j ∈ s, ∑ k, ∫ x, c j k x ∂P) * ∑ k, ∫ x, g k x^2 ∂P := by
  let D (k : K) (x : Ω) : ℝ := ∑ j ∈ s, f j k x
  have cD (k : K) : Continuous (D k) := continuous_finsetSum _ fun j hj => (score j hj k).cont
  -- scores of different times are orthogonal
  have cross {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (k : K) (l : j < i) :
      ∫ x, f i k x * f j k x ∂P = 0 := by
    rw [← (score j hj k).parts (f i k) (fun _ => 0) (score i hi k).cont continuous_const
      fun x => ?_]
    · exact integral_zero _ _
    simp only [later i hi j hj l k]
    exact hasDerivAt_const _ _
  have square (k : K) : ∫ x, D k x^2 ∂P = ∑ j ∈ s, ∫ x, c j k x ∂P := by
    have e (x : Ω) : D k x^2 = ∑ i ∈ s, ∑ j ∈ s, f i k x * f j k x := by
      rw [sq,Finset.sum_mul_sum]
    simp only [e]
    rw [integral_finsetSum _ fun i hi => compact_int (f := fun x => ∑ j ∈ s, f i k x * f j k x)
      (continuous_finsetSum _ fun j hj => (score i hi k).cont.mul (score j hj k).cont)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j hj => compact_int (f := fun x => f i k x * f j k x)
      ((score i hi k).cont.mul (score j hj k).cont),Finset.sum_eq_single_of_mem i hi]
    · exact ((score i hi k).parts _ _ (score i hi k).cont (cc i hi k) (own i hi k)).symm
    intro j hj ne
    rcases lt_or_gt_of_ne ne with l | l
    · exact cross hi hj k l
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (cross hj hi k l)
    exact mul_comm _ _
  have mixed (k : K) : ∫ x, g k x * D k x ∂P = s.card * ∫ x, g' k x ∂P := by
    simp only [D,Finset.mul_sum]
    rw [integral_finsetSum _ fun j hj => compact_int (f := fun x => g k x * f j k x)
        ((cg k).mul (score j hj k).cont),
      Finset.sum_congr rfl fun j hj =>
        ((score j hj k).parts _ _ (cg k) (cg' k) (dg j hj k)).symm,Finset.sum_const,nsmul_eq_mul]
  have h := cauchy_sum (P := P) cD cg
  simp only [mixed,square,← Finset.mul_sum] at h
  rwa [Finset.sum_comm] at h

end
end
end Theory.WilsonScore
