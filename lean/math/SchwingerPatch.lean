import math.SchwingerTrace

/-!
# Uniqueness at an open part of the real edge

A quadratic bound permits extension by zero across an interval.
The identity theorem then forces vanishing throughout the lower
half-plane. In several variables a real ball at positive depth
is also a uniqueness set.
-/
namespace Theory.SchwingerPatch
open Filter Topology Set Metric Complex
open HeatWords (domain)
open FiniteEdge (point embed)
noncomputable section

def patch (f : ℂ → ℂ) (z : ℂ) := if z.im < 0 then f z else 0

theorem flat {f : ℂ → ℂ} {C : ℝ → ℝ} (a : Continuous C)
    {δ : ℝ} (b : ∀ z : ℂ, ‖z‖ < δ → z.im < 0 → ‖f z‖ ≤ C z.re * z.im^2)
    {z : ℂ} (p : ‖z‖ < δ) (q : z.im = 0) : HasDerivAt (patch f) 0 z := by
  have k : Continuous (fun w : ℂ => |C w.re| * ‖w-z‖) := by fun_prop
  have l : Tendsto (fun w : ℂ => |C w.re| * ‖w-z‖) (𝓝[≠] z) (𝓝 0) := by
    simpa using (k.continuousWithinAt (s := {z}ᶜ) (x := z)).tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  refine squeeze_zero_norm' ?_ l
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (continuous_norm.continuousAt.eventually (gt_mem_nhds p))] with w hw e
  have j : w ≠ z := hw
  have d : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr j)
  have u : patch f z = 0 := ite_eq_right (not_lt.mpr q.ge)
  rw [slope_def_field,u,sub_zero,norm_div]
  apply (div_le_iff₀ d).mpr
  by_cases i : w.im < 0
  · have m : |w.im| ≤ ‖w-z‖ := by
      simpa only [sub_im,q,sub_zero] using abs_im_le_norm (w-z)
    rw [patch,ite_eq_left i,mul_assoc,← sq]
    exact (b w e i).trans (mul_le_mul (le_abs_self _)
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) m 2) (sq_nonneg _) (abs_nonneg _))
  rw [patch,ite_eq_right i,norm_zero]
  positivity

theorem vanishes {f : ℂ → ℂ} (h : DifferentiableOn ℂ f HeatBoundary.lower)
    {C : ℝ → ℝ} (a : Continuous C) {δ : ℝ} (v : 0 < δ)
    (b : ∀ z : ℂ, ‖z‖ < δ → z.im < 0 → ‖f z‖ ≤ C z.re * z.im^2) :
    EqOn f (fun _ => 0) HeatBoundary.lower := by
  let U := ball (0:ℂ) δ ∪ HeatBoundary.lower
  have o : IsOpen HeatBoundary.lower := isOpen_lt continuous_im continuous_const
  have d : AnalyticOnNhd ℂ (patch f) U := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_ball.union o)
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy z.im 0 with p|p|p
    · apply (h.differentiableAt (o.mem_nhds p)).congr_of_eventuallyEq
      filter_upwards [o.mem_nhds p] with w hw using ite_eq_left hw
    · have u : ‖z‖ < δ := by
        simpa using hz.resolve_right (show z ∉ HeatBoundary.lower from not_lt.mpr p.ge)
      exact (flat a b u p).differentiableAt
    · apply differentiableAt_const (c := (0:ℂ)) |>.congr_of_eventuallyEq
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds p)] with w hw
      exact ite_eq_right (not_lt.mpr hw.le)
  let t := ((δ/2:ℝ):ℂ)*I
  have small : ‖t‖ < δ := by simpa [t,abs_of_pos v] using half_lt_self v
  have pos : 0 < t.im := by simpa [t] using half_pos v
  have m : IsPreconnected U :=
    IsPreconnected.union (-t) (by simpa using small)
      (show (-t).im < 0 by rw [neg_im]; exact neg_lt_zero.mpr pos)
      (convex_ball (0:ℂ) δ).isPreconnected (convex_halfSpace_lt imLm.isLinear 0).isPreconnected
  have e : EqOn (patch f) (fun _ => 0) U := by
    refine d.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const m
      (Or.inl (show t ∈ ball (0:ℂ) δ by simpa using small)) ?_
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds pos)] with w hw
    exact ite_eq_right (not_lt.mpr hw.le)
  intro z hz
  exact (show patch f z = f z from ite_eq_left hz).symm.trans (e (Or.inr hz))

variable {ι : Type} [Fintype ι]

theorem real_ball {W : (ι → ℂ) → ℂ} (a : DifferentiableOn ℂ W (domain ι))
    {V : Set (ι → ℝ)} (o : IsOpen V) (ne : V.Nonempty)
    (h : ∀ x ∈ V, W (point 1 x) = 0) : EqOn W (fun _ => 0) (domain ι) := by
  classical
  have m : IsOpen HeatBoundary.lower := isOpen_lt continuous_im continuous_const
  have u : IsPreconnected HeatBoundary.lower := (convex_halfSpace_lt imLm.isLinear 0).isPreconnected
  have step (S : Finset ι) (z : ι → ℂ) (b : z ∈ domain ι)
      (x : ι → ℝ) (v : x ∈ V) (e : ∀ i, i ∉ S → z i = point 1 x i) : W z = 0 := by
    induction S using Finset.induction_on generalizing z x with
    | empty =>
      rw [show z = point 1 x from funext fun i => e i (Finset.notMem_empty i)]
      exact h x v
    | @insert i S hi ih =>
      let path := fun w : ℂ => fun j : ι => if j = i then w else z j
      let line := fun t : ℝ => fun j : ι => if j = i then t else x j
      let cut := fun t : ℝ => (t:ℂ) - I
      have d : Differentiable ℂ path := by
        refine differentiable_pi.mpr fun j => ?_
        by_cases p : j = i <;> simp [path,p]
      have c : Continuous line := by
        refine continuous_pi fun j => ?_
        by_cases p : j = i <;> simp [line,p] <;> fun_prop
      have n : ∀ᶠ t in 𝓝 (x i), line t ∈ V := by
        apply (c.tendsto _).eventually
        apply o.eventually_mem
        have l : line (x i) = x := by
          funext j
          by_cases p : j = i <;> simp [line,p]
        exact l.symm ▸ v
      have g : MapsTo path HeatBoundary.lower (domain ι) := by
        intro w hw j
        unfold path
        split
        · exact hw
        · exact b j
      have p : cut (x i) ∈ HeatBoundary.lower := by simp [cut,HeatBoundary.lower]
      have z0 : EqOn (W ∘ path) (fun _ => 0) HeatBoundary.lower := by
        refine ((a.comp d.differentiableOn g).analyticOnNhd m).eqOn_of_preconnected_of_mem_closure
          analyticOnNhd_const u p ?_
        have cc : Continuous cut := by unfold cut; fun_prop
        apply mem_closure_of_tendsto ((cc.tendsto (x i)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (x i))))
        filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds n] with t ht vt
        refine ⟨ih (path (cut t)) (g (by simp [cut,HeatBoundary.lower])) (line t) vt ?_,?_⟩
        · intro j hj
          by_cases q : j = i
          · simp [path,line,cut,q,FiniteEdge.coords]
          simp only [path,line,FiniteEdge.coords,ite_eq_right q]
          simpa only [FiniteEdge.coords] using e j (by simp [q,hj])
        intro bad
        have b' := congrArg re (show cut t = cut (x i) from bad)
        exact (show x i < t from ht).ne (by simpa [cut] using b'.symm)
      have r : path (z i) = z := by
        funext j
        by_cases p : j = i <;> simp [path,p]
      simpa only [Function.comp_apply,r] using z0 (b i)
  obtain ⟨x,hx⟩ := ne
  exact fun z p => step Finset.univ z p x hx (by simp)

end
end Theory.SchwingerPatch
