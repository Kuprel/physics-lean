import FromAxioms.EnergyTests
import FromAxioms.IntensityAction

/-!
# Two quadratures of a finite selection of action terms

One detector gain applies to every selected finite set at the
unscaled point. No infinite sum or ordering of the terms is used
to specify a reading. In particular, the experiment permits a
selection made according to the sign of one quadrature.
-/
namespace FromAxioms
noncomputable section
open Set SourceNode

variable {ι : Type*}

/-- The two binary tests have a common positive gain and a half-scale
zero. A finite selection can include or omit any term independently. -/
def SourceNode.A19.fixedGain (a : ι → ℂ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∀ S : Finset ι,
    1/2 + g * (∑ i ∈ S, a i).re ∈ Icc (0:ℝ) 1 ∧
    1/2 + g * (∑ i ∈ S, a i).im ∈ Icc (0:ℝ) 1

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

theorem convergent_local_expansion {a : ι → ℂ} (lab : A19.fixedGain a) :
    Summable fun i => ‖a i‖ := by
  obtain ⟨g,hg,test⟩ := lab
  exact absolute_complex a (K := (1/2)/g) fun S =>
    ⟨range_bound hg (test S).1,range_bound hg (test S).2⟩

theorem rescaled {a : ι → ℂ} (lab : A19.fixedGain a) (d k : ι → ℕ) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      Summable (fun i => ‖(t ^ d i * u ^ k i) • a i‖) :=
  (EnergyTests.expansion a d k).mpr (convergent_local_expansion lab)

open ActionBasis ActionSeries Charges

/-- Feed the measured bound directly into the estimate for the
five leading sectors. No convergence input remains. -/
theorem leading {M : Type*} [AddCommGroup M] [Module ℂ M]
    {n : ℕ} {q r : ℝ} (P : Word → M) (hn : 0 < n)
    (A B : PolarizationRates.ArrayProbe)
    (h₀ : PolarizationRates.unchanged A (ChargeTests.copies n (family q r)) 0)
    (h₁ : PolarizationRates.unchanged B (ChargeTests.copies n (family q r)) 1)
    (symm : ActionSeries.symmetric P q r) (eval : Word → M → ℂ)
    (h : IntensityAction.Evaluation P eval)
    (lab : A19.fixedGain fun w => eval w (P w))
    {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(∑' w, scaled t s eval w (P w)) - five (retained P) (scaled t s eval)‖ ≤
      (t^5 + s^3) * ∑' w, ‖eval w (P w)‖ :=
  IntensityAction.leading P hn A B h₀ h₁ symm eval h (convergent_local_expansion lab) ht hs

end ExpansionReadings
end
end FromAxioms
