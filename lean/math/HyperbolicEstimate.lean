import math.HyperbolicStability
import math.HyperbolicApproximation

/-!
# The two-sided energy inequality for approximate solutions
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

theorem gronwall {E F : ℝ → ℝ} {a t D L : ℝ} (hl : 1 ≤ L) (hd : 0 ≤ D)
    (he : ∀ s, 0 ≤ E s) (der : ∀ s, HasDerivAt E (F s) s)
    (b : ∀ s, |s-a| ≤ |t-a| → |F s| ≤ L*E s+D) :
    E t ≤ (E a+D)*exp (L*|t-a|) := by
  obtain ⟨σ,hσ,e⟩ : ∃ σ : ℝ, |σ| = 1 ∧ a + σ * |t-a| = t := by
    rcases le_total a t with l|l
    · exact ⟨1,abs_one,by rw [abs_of_nonneg (sub_nonneg.mpr l)]; ring⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos (sub_nonpos.mpr l)]; ring⟩
  let g := fun s => E (a+σ*s)+D
  have dg (s) : HasDerivAt g (F (a+σ*s)*σ) s := by
    have p : HasDerivAt (fun y => a + σ*y) σ s := by
      simpa using (((hasDerivAt_id' s).const_mul σ).const_add a)
    exact ((der _).comp s p).add_const _
  have ub (s) (hs : s ∈ Ico 0 |t-a|) :
      ‖F (a+σ*s)*σ‖ ≤ L * ‖g s‖ + 0 := by
    have es : |a + σ*s-a| = s := by
      rw [add_sub_cancel_left,abs_mul,hσ,one_mul,abs_of_nonneg hs.1]
    simp only [g,Real.norm_eq_abs,abs_mul,hσ,mul_one,add_zero,abs_of_nonneg (add_nonneg (he _) hd)]
    nlinarith [b (a+σ*s) (es.le.trans hs.2.le)]
  have ini : ‖g 0‖ ≤ E a+D := by simp [g,abs_of_nonneg (add_nonneg (he _) hd)]
  have l := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s _ => (dg s).continuousAt.continuousWithinAt)
    (fun s _ => (dg s).hasDerivWithinAt) ini ub _ (right_mem_Icc.mpr (abs_nonneg _))
  rw [sub_zero,gronwallBound_ε0,Real.norm_eq_abs] at l
  exact (le_add_of_nonneg_right hd).trans
    ((le_abs_self _).trans (by simpa only [g,e] using l))

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι} {f u r : Vector ι}
  {a R h t B : ℝ} {n : ℕ}

def work (n : ℕ) (u v : Vector ι) (t : ℝ) :=
  ∑ w ∈ words n, ∑ i, pair t (jet w (u i)) (jet w (v i))

theorem work_bound (hk : IsCompact K) (hu : ∀ i, Localized K (u i))
    (hf : ∀ i, Localized K (f i)) (n t) :
    |work n u f t| ≤ energy n u t + energy n f t := by
  unfold work energy
  rw [← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
    young_pair hk ((hu i).jets hk w) ((hf i).jets hk w) t)

theorem work_add {v : Vector ι} (hk : IsCompact K) (hu : ∀ i, Localized K (u i))
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hv : ∀ i, ContDiff ℝ ∞ (v i)) (n t) :
    work n u (f+v) t = work n u f t + work n u v t := by
  unfold work
  simp only [Pi.add_apply,jet_add (hf _) (hv _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => pair_add hk ((hu i).jets hk w)
    (smooth_jet (hf i) w) (smooth_jet (hv i) w)

theorem energy_rate (hk : IsCompact K) (hu : ∀ i, Localized K (u i)) (n t) :
    HasDerivAt (energy n u) (2 * work n u (fun i => dir T (u i)) t) t := by
  unfold work energy
  simp only [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun w _ => HasDerivAt.fun_sum fun i _ => ?_
  rw [jet_dir (hu i).smooth]
  exact mass_rate hk ((hu i).jets hk w) t

theorem energy_zero (hu : ∀ i, Localized K (u i)) (hz : ∀ i x, u i (a,x) = 0) (n) :
    energy n u a = 0 := by
  simp [energy,mass,pair,zero_jets (hu _).smooth (hz _)]


def factor (ι : Type) [Fintype ι] (K : Set Space) (n : ℕ) : ℝ :=
  ∑ _ ∈ words n, ∑ _ : ι, volume.real K

theorem factor_nonneg (ι : Type) [Fintype ι] (K n) : 0 ≤ factor ι K n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem energy_bound (hk : IsCompact K) (hu : ∀ i, Localized K (u i))
    (hc : Cap n u t B) : energy n u t ≤ factor ι K n * B^2 := by
  unfold energy factor
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun i _ =>
    mass_bound hk ((hu i).jets hk w) (hc i w (mem_words.mp hw))

theorem Trial.rate_bound (tr : Trial K a h A f u r) (ha : A.In K) (hh : 0 < h)
    (hk : IsCompact K) (hf : ∀ i, Localized K (f i)) {C : ℝ}
    (c : ∀ S : Slice ι K a R, |work n S.u (stencil A S.h S.u) S.t| ≤ C * energy n S.u S.t)
    (ht : |t-a| ≤ R) (cap : Cap n (f-r) t B) :
    |2 * work n u (fun i => dir T (u i)) t| ≤
      (2*C+2) * energy n u t + 2 * factor ι K n * B^2 := by
  have eq : (fun i => dir T (u i)) = stencil A h u + (f-r) := by
    funext i
    simp [tr.rate,add_sub_assoc]
  have hs (i) := (hf i).sub (tr.error i)
  rw [eq,work_add (v := f-r) hk tr.loc (fun i =>
    (ha.stencil (fun j => (tr.loc j).smooth) h i).smooth) (fun i => (hs i).smooth),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have l : |work n u (stencil A h u) t| ≤ C * energy n u t :=
    c ⟨u,tr.loc,h,hh,t,ht⟩
  have w := (work_bound hk tr.loc hs n t).trans
    (add_le_add le_rfl (energy_bound hk hs cap))
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add l w))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

theorem uniform_energy (ha : A.In K) (hk : IsCompact K) (a R : ℝ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {h f u r B}, Trial K a h A f u r → 0 < h →
      (∀ i, Localized K (f i)) → (∀ s, |s-a| ≤ R → Cap n (f-r) s B) →
      ∀ t, |t-a| ≤ R → energy n u t ≤ M*B^2 := by
  obtain ⟨C,hc,c⟩ := stable ha hk n a R
  have ff := factor_nonneg ι K n
  refine ⟨2 * factor ι K n * exp ((2*C+2)*R),by positivity,
    fun {h f u r B} tr hh hf cap t ht => ?_⟩
  have l := gronwall (a:=a) (t:=t) (L:=2*C+2)
    (D:=2*factor ι K n * B^2) (by linarith) (by positivity)
    (energy_nonneg n u) (energy_rate hk tr.loc n) (fun s hs =>
      tr.rate_bound ha hh hk hf c (hs.trans ht) (cap s (hs.trans ht)))
  rw [energy_zero tr.loc tr.data,zero_add] at l
  refine l.trans ?_
  calc
    _ ≤ 2*factor ι K n * B^2 * exp ((2*C+2)*R) := by gcongr
    _ = _ := by ring

end
end Theory.Hyperbolic
