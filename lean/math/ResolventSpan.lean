import Mathlib
import math.Irreducible

/-!
# Resolvents separate a finite nonnegative spectrum

A linear identity valid on almost all the kernels x / ((1−t)x + t)
holds on every function vanishing at zero, provided the identity depends
only on finitely many nonnegative arguments. The proof removes one point
at a time. It uses neither an inverse at zero nor a limiting regularization.
-/
namespace Theory.ResolventSpan
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def kernel (t x : ℝ) := x / ((1-t)*x+t)

abbrev interval := volume.restrict (Ioo (0 : ℝ) 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem zero_at_one {f : ℝ → E} (hc : ContinuousAt f 1)
    (h : ∀ᵐ t ∂interval, f t = 0) : f 1 = 0 := by
  by_contra ne
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.eventually_ne ne)
  have pos : volume (Ioo (max a 0) 1) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt ha zero_lt_one))).ne'
  obtain ⟨t,⟨low,hi⟩,eq⟩ := ((frequently_ae_mem_iff.mpr pos).and_eventually
    ((ae_restrict_iff' measurableSet_Ioo).mp h)).exists
  exact sub ⟨(le_max_left _ _).trans_lt low,hi.trans hb⟩
    (eq ⟨(le_max_right _ _).trans_lt low,hi⟩)

def Depends (s : Finset ℝ) (L : (ℝ → ℝ) →ₗ[ℝ] E) :=
  ∀ f g, (∀ x ∈ s, f x = g x) → L f = L g

private theorem at_one {s : Finset ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] E}
    (d : Depends s L) (z : ∀ᵐ t ∂interval, L (kernel t) = 0) : L id = 0 := by
  classical
  let point (x y : ℝ) := if x = y then (1 : ℝ) else 0
  have e (f : ℝ → ℝ) : L f = ∑ x ∈ s, f x • L (point x) := by
    simp_rw [← map_smul,← map_sum]
    apply d
    intro x hx
    simp [Finset.sum_apply,point,hx]
  have c : ContinuousAt (fun t => L (kernel t)) 1 := by
    rw [show (fun t => L (kernel t)) = (fun t => ∑ x ∈ s, kernel t x • L (point x)) from
      funext fun t => e (kernel t)]
    apply tendsto_finsetSum
    intro x _
    refine Filter.Tendsto.smul ?_ tendsto_const_nhds
    exact (show ContinuousAt (fun t => kernel t x) 1 from
      continuousAt_const.div (by fun_prop) (by norm_num)).tendsto
  have a := zero_at_one c z
  simpa only [show kernel 1 = id by ext; simp [kernel]] using a

private def remove (a : ℝ) (L : (ℝ → ℝ) →ₗ[ℝ] E) : (ℝ → ℝ) →ₗ[ℝ] E where
  toFun f := L (fun x => (x-a)*f x)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext
    simp [mul_add]
  map_smul' r f := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext
    simp [mul_left_comm]

private theorem step {s : Finset ℝ} {L : (ℝ → ℝ) →ₗ[ℝ] E}
    (h : ∀ x ∈ s, 0 ≤ x) (d : Depends s L) (z : ∀ᵐ t ∂interval, L (kernel t) = 0)
    (a : ℝ) : ∀ᵐ t ∂interval, remove a L (kernel t) = 0 := by
  filter_upwards [z,ae_restrict_mem measurableSet_Ioo] with t ht hi
  have eq : (1-t) • remove a L (kernel t) =
      L id - (t + (1-t)*a) • L (kernel t) := by
    change (1-t) • L (fun x => (x-a)*kernel t x) = _
    rw [← map_smul,← map_smul,← map_sub]
    apply d
    intro x hx
    have den : 0 < (1-t)*x+t := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hi.2.le) (h x hx)) hi.1
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,id,kernel]
    field_simp
    ring
  rw [at_one d z,ht,smul_zero,sub_zero] at eq
  exact (smul_eq_zero.mp eq).resolve_left (sub_pos.mpr hi.2).ne'

theorem separate (s : Finset ℝ) (h : ∀ x ∈ s, 0 ≤ x)
    (L : (ℝ → ℝ) →ₗ[ℝ] E) (d : Depends s L)
    (z : ∀ᵐ t ∂interval, L (kernel t) = 0) (f : ℝ → ℝ) (hf : f 0 = 0) : L f = 0 := by
  classical
  induction s using Finset.induction_on generalizing L f with
  | empty => exact (d f 0 (by simp)).trans (map_zero L)
  | @insert a s ha ih =>
    let u := f a / a
    let g (x : ℝ) := (f x - u*x)/(x-a)
    have gd : Depends s (remove a L) := by
      intro b c he
      apply d
      intro x hx
      rcases Finset.mem_insert.mp hx with e | e
      · simp [e]
      · rw [he x e]
    have ind := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      _ gd (step h d z a) g (by simp [g,hf])
    have e : L f = remove a L g + u • L id := by
      change L f = L (fun x => (x-a)*g x) + u • L id
      rw [← map_smul,← map_add]
      apply d
      intro x _
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,id]
      by_cases j : x = a
      · subst x
        by_cases k : a = 0
        · simp [k,hf]
        · simp [u,div_mul_cancel₀ _ k]
      · unfold g
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr j)]
        ring
    rw [e,ind,at_one d z,smul_zero,zero_add]

end
end Theory.ResolventSpan
