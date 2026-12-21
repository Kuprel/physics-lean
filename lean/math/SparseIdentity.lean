import math.SparseTube

/-!
# Continuation from an accumulating grid in each time coordinate

The measurements form a product of countable sequences. First vary
one slot at a time inside separated strips. Then continue on a
complex line to any point of the ordered tube.
-/
namespace Theory.SparseTube
noncomputable section
set_option autoImplicit false
open Set Complex Filter Topology

structure Sampling (δ : ℕ → ℝ) : Prop where
  small : ∀ j, |δ j| < 1/3
  off : ∀ j, δ j ≠ 0
  limit : Tendsto δ atTop (𝓝 0)

def offset (j : ℕ) := (1/((j:ℝ)+1))/4

theorem offset_grid : Sampling offset := by
  constructor
  · intro j
    unfold offset
    rw [abs_of_pos (by positivity),div_lt_iff₀ (by norm_num : (0:ℝ) < 4),
      div_lt_iff₀ (by positivity)]
    linarith [show 0 ≤ (j:ℝ) by positivity]
  · intro j
    unfold offset
    positivity
  unfold offset
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (4:ℝ)

variable {n : ℕ} {δ : ℕ → ℝ} {f g : Times n → ℂ} {z : Times n}

theorem Sampling.accumulates (a : Sampling δ) :
    Tendsto (fun j => (δ j : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => ?_⟩
  · simpa [Function.comp_def] using (continuous_ofReal.tendsto _).comp a.limit
  exact ofReal_ne_zero.mpr (a.off j)

def slice (z : Times n) (i : Fin n) (w : ℂ) : Times n :=
  Function.update z i (((i.val:ℂ)+w) * I)

theorem slice_in (hz : z ∈ box n) (i : Fin n) {w : ℂ} (h : w ∈ band) :
    slice z i w ∈ box n := by
  intro j
  by_cases e : j = i
  · subst j
    simpa [slice] using (show |w.re| < 1/3 from h)
  simpa [slice,e] using hz j

theorem analytic_slice (h : DifferentiableOn ℂ f (tube n)) (hz : z ∈ box n) (i : Fin n) :
    AnalyticOnNhd ℂ (f ∘ slice z i) band := by
  have c : Differentiable ℂ (slice z i) := by
    apply differentiable_pi.mpr
    intro j
    by_cases e : j = i
    · subst j
      simp only [slice,Function.update_self]
      fun_prop
    simp only [slice,Function.update_of_ne e]
    fun_prop
  exact (h.comp c.differentiableOn
    (fun _ e => inside (slice_in hz i e))).analyticOnNhd open_band

variable (hf : DifferentiableOn ℂ f (tube n)) (hg : DifferentiableOn ℂ g (tube n))
  (a : Sampling δ) (e : ∀ k : Fin n → ℕ, f (grid (δ ∘ k)) = g (grid (δ ∘ k)))
include hf hg a e

theorem successive (S : Finset (Fin n)) (hz : z ∈ box n)
    (known : ∀ i ∉ S, ∃ m, z i = ((i.val:ℂ) + δ m) * I) : f z = g z := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    choose k b using fun i => known i (Finset.notMem_empty i)
    rw [show z = grid (δ ∘ k) from funext b,e]
  | @insert i S p ih =>
    have r : EqOn (f ∘ slice z i) (g ∘ slice z i) band := by
      refine (analytic_slice hf hz i).eqOn_of_preconnected_of_frequently_eq
        (analytic_slice hg hz i) convex_band.isPreconnected
        (show (0:ℂ) ∈ band by norm_num [band]) (a.accumulates.frequently ?_)
      refine Frequently.of_forall fun j => ih
        (slice_in hz i (show (δ j:ℂ) ∈ band by simpa [band] using a.small j)) ?_
      intro k b
      by_cases q : k = i
      · subst k
        exact ⟨j,Function.update_self ..⟩
      rw [slice,Function.update_of_ne q]
      exact known k (by simp [b,q])
    let w := -(z i)*I - (i.val:ℂ)
    have j : w ∈ band := by
      simpa [w,band] using hz i
    have d : slice z i w = z := by
      rw [slice,show ((i.val:ℂ)+w)*I = z i by
        rw [show (i.val:ℂ)+w = -(z i)*I by unfold w; ring,mul_assoc,I_mul_I,neg_mul_neg,mul_one],
        Function.update_eq_self]
    simpa only [Function.comp_apply,d] using r j

theorem box_eq : EqOn f g (box n) :=
  fun _ h => successive hf hg a e Finset.univ h (by simp)

theorem determine : EqOn f g (tube n) := by
  intro u hu
  let U := line u ⁻¹' tube n
  have q : IsOpen U := open_tube.preimage (holomorphic_line u).continuous
  let L := ((↑) : ℝ → ℂ) '' Icc (0:ℝ) 1
  have m : L ⊆ U := by
    rintro _ ⟨r,hr,rfl⟩
    exact segment hu hr
  have h (p : Times n → ℂ) (k : DifferentiableOn ℂ p (tube n)) :
      AnalyticOnNhd ℂ (p ∘ line u) L :=
    ((k.comp (holomorphic_line u).differentiableOn (mapsTo_preimage _ _)).analyticOnNhd q).mono m
  have b : (0:ℂ) ∈ L := ⟨0,left_mem_Icc.mpr zero_le_one,ofReal_zero⟩
  have t : line u 0 ∈ box n := by simpa [show line u 0 = anchor by ext; simp [line]] using
    (center (n := n))
  have c := ((holomorphic_line u).continuous.tendsto 0).eventually (open_box.mem_nhds t)
  have k := (h f hf).eqOn_of_preconnected_of_eventuallyEq (h g hg)
    (isPreconnected_Icc.image _ continuous_ofReal.continuousOn) b
    (c.mono fun _ r => box_eq hf hg a e r)
  have r : line u 1 = u := by ext; simp [line]
  simpa only [Function.comp_apply,r] using k
    (show (1:ℂ) ∈ L from ⟨1,right_mem_Icc.mpr zero_le_one,ofReal_one⟩)

end
end Theory.SparseTube
