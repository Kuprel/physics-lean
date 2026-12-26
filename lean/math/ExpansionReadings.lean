import Mathlib
import math.Irreducible

/-!
# Two quadratures of a finite selection of action terms

One detector gain applies to every selected finite set at the
unscaled point. No infinite sum or ordering of the terms is used
to specify a reading. In particular, the experiment permits a
selection made according to the sign of one quadrature.
-/
namespace Theory
noncomputable section
open Set

variable {ι : Type*}

namespace ExpansionReadings

theorem range_bound {g x : ℝ} (hg : 0 < g)
    (read : 1/2 + g * x ∈ Icc (0:ℝ) 1) : |x| ≤ (1/2)/g := by
  rw [le_div_iff₀ hg,mul_comm,← abs_of_pos hg,← abs_mul,abs_le]
  constructor <;> linarith [read.1,read.2]

/-- A bound on every finite sum also controls the positive and negative
parts separately. A bound on the initial segments alone would not suffice. -/
theorem absolute_real (a : ι → ℝ) {K : ℝ}
    (bound : ∀ S : Finset ι, |∑ i ∈ S, a i| ≤ K) :
    Summable fun i => |a i| := by
  classical
  refine summable_of_sum_le (c := 2*K) (fun i => abs_nonneg _) ?_
  intro S
  have u := (abs_le.mp (bound (S.filter fun i => 0 ≤ a i))).2
  have v := (abs_le.mp (bound (S.filter fun i => ¬ 0 ≤ a i))).1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 ≤ a i)]
  have e : (∑ i ∈ S.filter (fun i => 0 ≤ a i), |a i|) =
      ∑ i ∈ S.filter (fun i => 0 ≤ a i), a i := by
    exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
  have f : (∑ i ∈ S.filter (fun i => ¬ 0 ≤ a i), |a i|) =
      ∑ i ∈ S.filter (fun i => ¬ 0 ≤ a i), -a i := by
    exact Finset.sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  rw [e,f,Finset.sum_neg_distrib]
  linarith

theorem absolute_complex (a : ι → ℂ) {K : ℝ}
    (h : ∀ S : Finset ι, |(∑ i ∈ S, a i).re| ≤ K ∧ |(∑ i ∈ S, a i).im| ≤ K) :
    Summable fun i => ‖a i‖ := by
  have hr := absolute_real (fun i => (a i).re) (K := K)
    (fun S => by simpa only [Complex.re_sum] using (h S).1)
  have hi := absolute_real (fun i => (a i).im) (K := K)
    (fun S => by simpa only [Complex.im_sum] using (h S).2)
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i =>
    Complex.norm_le_abs_re_add_abs_im (a i)) (hr.add hi)

/-- A single scale works for every finite mask in both quadratures. -/
def BoundedMasks (a : ι → ℂ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∀ S : Finset ι,
    1/2 + g * (∑ i ∈ S, a i).re ∈ Icc (0:ℝ) 1 ∧
    1/2 + g * (∑ i ∈ S, a i).im ∈ Icc (0:ℝ) 1

theorem gain_of_bound {K : ℝ} (h : 0 ≤ K) :
    ∃ g : ℝ, 0 < g ∧ ∀ x : ℝ, |x| ≤ K → 1/2 + g*x ∈ Icc (0:ℝ) 1 := by
  let g := (1/2) / (K+1)
  have hg : 0 < g := by unfold g; positivity
  refine ⟨g,hg,fun x hx => ?_⟩
  have p : g * (K+1) = 1/2 := div_mul_cancel₀ _ (by positivity)
  have h' : |g*x| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos hg,← p]
    exact mul_le_mul_of_nonneg_left (by linarith) hg.le
  exact ⟨by linarith [(abs_le.mp h').1],by linarith [(abs_le.mp h').2]⟩

/-- Bounded mask readings are equivalent to absolute summability even
for an arbitrary, possibly uncountable, index type. -/
theorem bounded_masks_iff {a : ι → ℂ} : BoundedMasks a ↔ Summable fun i => ‖a i‖ := by
  constructor
  · rintro ⟨g,hg,test⟩
    exact absolute_complex a (K := (1/2)/g) fun S =>
      ⟨range_bound hg (test S).1,range_bound hg (test S).2⟩
  · intro h
    obtain ⟨g,hg,scale⟩ := gain_of_bound (tsum_nonneg (fun i => norm_nonneg (a i)))
    refine ⟨g,hg,fun S => ?_⟩
    have bound := (norm_sum_le S a).trans (h.sum_le_tsum S (fun i _ => norm_nonneg (a i)))
    exact ⟨scale _ ((Complex.abs_re_le_norm _).trans bound),
      scale _ ((Complex.abs_im_le_norm _).trans bound)⟩

theorem finite_masks [Finite ι] (a : ι → ℂ) : BoundedMasks a := by
  let := Fintype.ofFinite ι
  exact bounded_masks_iff.mpr (hasSum_fintype _).summable

end ExpansionReadings
end
end Theory
