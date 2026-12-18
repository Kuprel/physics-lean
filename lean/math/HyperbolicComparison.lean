import math.HyperbolicCut
import math.CompactDerivative

/-!
# Weighted slice comparison on an interval in either time direction
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

theorem decreasing_weight {E F : ℝ → ℝ} {a b C : ℝ}
    (hd : ∀ t, HasDerivAt E (F t) t)
    (h : ∀ t ∈ uIcc a b, (b-a)*F t ≤ C*E t)
    {t : ℝ} (ht : t ∈ uIcc a b) :
    ∃ s ∈ Icc (0:ℝ) 1, E t * exp (-C*s) ≤ E a := by
  rw [← segment_eq_uIcc,segment_eq_image_lineMap] at ht
  obtain ⟨s,hs,rfl⟩ := ht
  let τ : ℝ → ℝ := AffineMap.lineMap a b
  let g := fun x => E (τ x) * exp (-C*x)
  have dg (x) : HasDerivAt g
      (((b-a)*F (τ x) - C*E (τ x))*exp (-C*x)) x := by
    have l : HasDerivAt τ (b-a) x := by
      rw [show τ = fun s : ℝ => s*(b-a)+a from funext fun _ =>
        AffineMap.lineMap_apply_module' _ _ _]
      simpa using (((hasDerivAt_id' x).mul_const (b-a)).add_const a)
    have q : HasDerivAt (fun y => -C*y) (-C) x := by
      simpa using (hasDerivAt_id' x).const_mul (-C)
    convert ((hd _).comp x l).mul q.exp using 1
    all_goals first | rfl | (rw [Function.comp_apply]; ring)
  have anti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun x _ => (dg x).continuousAt.continuousWithinAt)
      (fun x _ => (dg x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(dg x).deriv]
    have hh : τ x ∈ uIcc a b := by
      rw [← segment_eq_uIcc,segment_eq_image_lineMap]
      exact ⟨x,interior_subset hx,rfl⟩
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h _ hh)) (exp_pos _).le
  refine ⟨s,hs,?_⟩
  simpa [g,τ] using anti (left_mem_Icc.mpr zero_le_one) hs hs.1

theorem vanishing_integral {E F : ℝ → ℝ} {a b C : ℝ}
    (hd : ∀ t, HasDerivAt E (F t) t) (hn : ∀ t, 0 ≤ E t) (hz : E a = 0)
    (h : ∀ t ∈ uIcc a b, (b-a)*F t ≤ C*E t) {t : ℝ} (ht : t ∈ uIcc a b) :
    E t = 0 := by
  obtain ⟨s,_,hs⟩ := decreasing_weight hd h ht
  rw [hz] at hs
  exact le_antisymm (nonpos_of_mul_nonpos_left hs (exp_pos _)) (hn t)

variable {K : Set Space} {f : Scalar}

theorem Localized.divergence (hf : Localized K f) (hk : IsCompact K) (t k) :
    (∫ x : Space, dir (axis k) f (t,x)) = 0 := by
  have hs : ContDiff ℝ 1 (fun x : Space => f (t,x)) :=
    (hf.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hc := HasCompactSupport.intro hk
    (show ∀ x ∉ K, f (t,x) = 0 from fun x hx => hf.outside _ hx)
  simp_rw [space_dir hf.smooth]
  exact (Theory.compact_boundary volume hs hc _).2

theorem Localized.zero_of_integral (hf : Localized K f) (hk : IsCompact K) (t)
    (hn : ∀ x, 0 ≤ f (t,x)) (hz : (∫ x : Space, f (t,x)) = 0) (x) :
    f (t,x) = 0 := by
  have c : Continuous fun y : Space => f (t,y) :=
    hf.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  by_contra h
  have q : 0 < ∫ y : Space, f (t,y) :=
    (integral_pos_iff_support_of_nonneg hn (hf.integrable hk t)).mpr
      (Measure.measure_pos_of_mem_nhds _ (c.isOpen_support.mem_nhds h))
  exact q.ne' hz


variable {ι : Type} [Fintype ι] {A : Coeff ι} {u : Vector ι} {w : Scalar}

theorem production_loc (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hw : Localized K w) (hk : IsCompact K) : Localized K (production w A u) :=
  ((hw.mul (smooth_density hu)).diff hk T).sub
    (Localized.sum Finset.univ fun k => (hw.mul (smooth_flux ha hu k)).diff hk (axis k))

theorem weighted_rate (ha : Smooth A) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hw : Localized K w) (hk : IsCompact K) (t : ℝ) :
    HasDerivAt (fun s => ∫ x : Space, (w * density u) (s,x))
      (∫ x : Space, production w A u (t,x)) t := by
  have e := hw.mul (smooth_density hu)
  have v (k) := hw.mul (smooth_flux ha hu k)
  have z (k) := ((v k).diff hk (axis k)).integrable hk t
  have iz : Integrable fun x : Space => ∑ k, dir (axis k) (w * flux A u k) (t,x) :=
    integrable_finsetSum _ fun k _ => z k
  have eq : (∫ x : Space, ∑ k, dir (axis k) (w * flux A u k) (t,x)) = 0 := by
    rw [integral_finsetSum _ (fun k _ => z k)]
    exact Finset.sum_eq_zero fun k _ => (v k).divergence hk t k
  simp only [production,Pi.sub_apply,Finset.sum_apply]
  rw [integral_sub ((e.diff hk T).integrable hk t) iz,eq,sub_zero]
  exact e.slice_rate hk t

end
end Theory.Hyperbolic
