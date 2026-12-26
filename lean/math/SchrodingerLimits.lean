import Mathlib
import math.Irreducible

/-!
# Limits of chosen representatives in complex L²

A representative of each orbit can be chosen separately at each time.
The null sets need not agree for different times. Both directions below
work without taking an uncountable intersection of sets of full measure.
-/
namespace Theory.SchrodingerMath
noncomputable section
open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
variable {f : J → Lp ℂ 2 μ} {F : J → X → ℂ} {g : Lp ℂ 2 μ}

private theorem squared (z : Lp ℂ 2 μ) :
    ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Dominated convergence on time-dependent representatives with
an arbitrary square-integrable envelope. -/
theorem l2_dominated {B : X → ℝ} (hbnd : MemLp B 2 μ)
    (end_bound : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖B x‖)
    (reps : ∀ i, ⇑(f i) =ᵐ[μ] F i)
    (bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖B x‖)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (g x))) :
    Tendsto f l (𝓝 g) := by
  let D (i : J) (x : X) := ‖F i x - g x‖ ^ 2
  have diff (i : J) : (fun x => ‖(f i - g) x‖ ^ 2) =ᵐ[μ] D i := by
    filter_upwards [Lp.coeFn_sub (f i) g,reps i] with x hx ex
    simp only [D,hx,Pi.sub_apply,ex]
  have meas (i : J) : AEStronglyMeasurable (D i) μ :=
    (((Lp.stronglyMeasurable (f i - g)).measurable.norm.pow_const 2).aestronglyMeasurable).congr (diff i)
  have integrable : Integrable (fun x => 4 * ‖B x‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm hbnd.aestronglyMeasurable).mp hbnd).const_mul _
  have hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖D i x‖ ≤ 4 * ‖B x‖ ^ 2 := by
    filter_upwards [bound] with i hi
    filter_upwards [hi,end_bound] with x hx gx
    have h := norm_sub_le (F i x) (g x)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D i x from sq_nonneg _)]
    calc
      _ ≤ (2 * ‖B x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith only [h,hx,gx]) 2
      _ = 4 * ‖B x‖ ^ 2 := by ring
  have hd : ∀ᵐ x ∂μ, Tendsto (fun i => D i x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [lim] with x hx
    simpa only [D,sub_self,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
      using ((hx.sub (tendsto_const_nhds (x := g x))).norm.pow 2)
  have h := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖B x‖ ^ 2)
    (Eventually.of_forall meas) hb integrable (f := fun _ => 0) hd
  have law (i : J) : (∫ x, D i x ∂μ) = ‖f i - g‖ ^ 2 :=
    (integral_congr_ae (diff i).symm).trans (squared _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [law,integral_zero,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using h.sqrt

/-- A dominated limit with a fixed pointwise bound equal to the
modulus of the proposed limit. -/
theorem l2_limit (reps : ∀ i, ⇑(f i) =ᵐ[μ] F i)
    (bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖g x‖)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (g x))) :
    Tendsto f l (𝓝 g) :=
  l2_dominated (Lp.memLp g).norm
    (Eventually.of_forall fun _ => (norm_norm _).symm.le) reps
    (by simpa only [norm_norm] using bound) lim

/-- An L² limit and an independently known pointwise limit must agree.
It suffices to compare along one countable subsequence. -/
theorem l2_identify [l.NeBot] (reps : ∀ i, ⇑(f i) =ᵐ[μ] F i)
    (h : Tendsto f l (𝓝 g)) {G : X → ℂ}
    (lim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (G x))) : ⇑g =ᵐ[μ] G := by
  obtain ⟨j,hj⟩ := l.exists_seq_tendsto
  obtain ⟨s,hs,ae⟩ := (tendstoInMeasure_of_tendsto_Lp (h.comp hj)).exists_seq_tendsto_ae
  have same : ∀ᵐ x ∂μ, ∀ n, f (j (s n)) x = F (j (s n)) x :=
    ae_all_iff.mpr fun n => reps _
  filter_upwards [lim,ae,same] with x hx gx eqx
  apply tendsto_nhds_unique gx
  exact (hx.comp (hj.comp hs.tendsto_atTop)).congr (fun n => (eqx n).symm)

end
end Theory.SchrodingerMath
