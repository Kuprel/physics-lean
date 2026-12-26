import Mathlib
import math.Irreducible

/-!
# Bounded analytic interpolation between two operator orderings

Use the vertical strip 0 ≤ Re z ≤ 1, with physical time running along the
imaginary direction. Hadamard's theorem controls the entire strip from
the two edges, including for Hilbert-valued functions.
-/

namespace Theory.ModularStrip
noncomputable section
open Complex HadamardThreeLines Set Filter Topology

abbrev inside := verticalStrip 0 1
abbrev strip := verticalClosedStrip 0 1

theorem cl : closure inside = strip := by
  unfold inside strip verticalStrip verticalClosedStrip
  rw [closure_preimage_re, closure_Ioo zero_ne_one]

theorem opened : IsOpen inside := isOpen_Ioo.preimage continuous_re
theorem subset : inside ⊆ strip := fun _ h => Ioo_subset_Icc_self h

def edge (t : ℝ) : ℂ := t * I

theorem left_mem (t : ℝ) : edge t ∈ strip := by
  change (edge t).re ∈ Icc (0 : ℝ) 1
  simp [edge]

theorem right_mem (t : ℝ) : 1 + edge t ∈ strip := by
  change (1 + edge t).re ∈ Icc (0 : ℝ) 1
  simp [edge]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : ℂ → E} {f g h k : ℝ → E}

structure Regular (F : ℂ → E) : Prop where
  hol : DiffContOnCl ℂ F inside
  bound : ∃ C : ℝ, ∀ z ∈ strip, ‖F z‖ ≤ C

def Boundary (f g : ℝ → E) : Prop :=
  ∃ F : ℂ → E, Regular F ∧ (∀ t, F (edge t) = f t) ∧ ∀ t, F (1 + edge t) = g t

theorem Regular.cont (H : Regular F) : ContinuousOn F strip := cl ▸ H.hol.continuousOn

theorem Regular.bdd (H : Regular F) : BddAbove ((norm ∘ F) '' strip) := by
  obtain ⟨C,hC⟩ := H.bound
  exact ⟨C, by rintro _ ⟨z,hz,rfl⟩; exact hC z hz⟩

theorem Regular.sub (H : Regular F) (K : Regular G) : Regular (F-G) := by
  obtain ⟨a,ha⟩ := H.bound
  obtain ⟨b,hb⟩ := K.bound
  exact ⟨H.hol.sub K.hol, a+b, fun z hz =>
    (norm_sub_le _ _).trans (add_le_add (ha z hz) (hb z hz))⟩

theorem Regular.three_lines (H : Regular F) {a b : ℝ}
    (hl : ∀ t, ‖F (edge t)‖ ≤ a) (hr : ∀ t, ‖F (1 + edge t)‖ ≤ b)
    (z : ℂ) (hz : z ∈ strip) : ‖F z‖ ≤ a ^ (1 - z.re) * b ^ z.re := by
  apply norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz H.hol H.bdd
  · intro w hw
    have hw' : w.re = 0 := hw
    have h := re_add_im w
    rw [hw', ofReal_zero, zero_add] at h
    exact (show edge w.im = w from h) ▸ hl w.im
  intro w hw
  have hw' : w.re = 1 := hw
  have h := re_add_im w
  rw [hw', ofReal_one] at h
  exact (show 1 + edge w.im = w from h) ▸ hr w.im

theorem Regular.estimate (H : Regular F) {c : ℝ} (hc : 0 < c)
    (hl : ∀ t, ‖F (edge t)‖ ≤ c) (hr : ∀ t, ‖F (1 + edge t)‖ ≤ c)
    (z : ℂ) (hz : z ∈ strip) : ‖F z‖ ≤ c := by
  have h := H.three_lines hl hr z hz
  rwa [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one] at h

theorem Regular.unique (H : Regular F) (K : Regular G)
    (hl : ∀ t, F (edge t) = G (edge t)) : EqOn F G strip := by
  obtain ⟨b,hb⟩ := (H.sub K).bound
  have he : EqOn F G inside := by
    intro z hz
    have h := (H.sub K).three_lines (a := 0) (by simp [hl])
      (fun t => hb _ (right_mem t)) z (subset hz)
    have hlt : z.re < 1 := hz.2
    rw [Real.zero_rpow (sub_ne_zero.mpr hlt.ne'), zero_mul, norm_le_zero_iff] at h
    exact sub_eq_zero.mp h
  rw [← cl]
  exact he.of_subset_closure H.hol.continuousOn K.hol.continuousOn subset_closure (Set.Subset.refl _)

theorem Boundary.add (H : Boundary f g) (K : Boundary h k) :
    Boundary (fun t => f t + h t) (fun t => g t + k t) := by
  obtain ⟨F,hF,l,r⟩ := H
  obtain ⟨G,hG,l',r'⟩ := K
  obtain ⟨a,ha⟩ := hF.bound
  obtain ⟨b,hb⟩ := hG.bound
  refine ⟨F+G, ⟨hF.hol.add hG.hol,a+b,fun z hz => (norm_add_le _ _).trans
    (add_le_add (ha z hz) (hb z hz))⟩, ?_, ?_⟩ <;> simp [l,r,l',r']

theorem Boundary.scale (H : Boundary f g) (c : ℂ) :
    Boundary (fun t => c • f t) (fun t => c • g t) := by
  obtain ⟨F,hF,l,r⟩ := H
  obtain ⟨a,ha⟩ := hF.bound
  refine ⟨c • F, ⟨hF.hol.const_smul c,‖c‖ * a,fun z hz => ?_⟩, ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha z hz) (norm_nonneg _)
  · simp [l]
  · simp [r]

theorem Boundary.const (c : E) : Boundary (fun _ => c) (fun _ => c) :=
  ⟨fun _ => c, ⟨⟨differentiableOn_const _,continuousOn_const⟩,
    ‖c‖,fun _ _ => le_rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem limit_regular [CompleteSpace E] {U : ℕ → ℂ → E} (h : ∀ n, Regular (U n))
    (hc : UniformCauchySeqOn U atTop strip) :
    ∃ F, Regular F ∧ TendstoUniformlyOn U F atTop strip := by
  classical
  have hx (z : ℂ) : ∃ y, z ∈ strip → Tendsto (fun n => U n z) atTop (𝓝 y) := by
    by_cases hz : z ∈ strip
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
      exact ⟨y, fun _ => hy⟩
    exact ⟨0,fun a => (hz a).elim⟩
  choose F hF using hx
  have hu := hc.tendstoUniformlyOn_of_tendsto hF
  refine ⟨F, ⟨⟨?_,?_⟩,?_⟩,hu⟩
  · exact (hu.mono subset).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (h n).hol.differentiableOn) opened
  · rw [cl]
    exact hu.continuousOn (Frequently.of_forall fun n => (h n).cont)
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  obtain ⟨C,hC⟩ := (h n).bound
  refine ⟨1+C, fun z hz => ?_⟩
  exact (norm_le_norm_sub_add (F z) (U n z)).trans
    (add_le_add (by rw [← dist_eq_norm]; exact (hn z hz).le) (hC z hz))

theorem Boundary.limit [CompleteSpace E] {u v : ℕ → ℝ → E}
    (H : ∀ n, Boundary (u n) (v n))
    (hf : TendstoUniformly u f atTop) (hg : TendstoUniformly v g atTop) : Boundary f g := by
  choose U hU l r using H
  have hC : UniformCauchySeqOn U atTop strip := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have h4 : 0 < ε/4 := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.mp hf _ h4).and
      (Metric.tendstoUniformly_iff.mp hg _ h4))
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (((hU m).sub (hU n)).estimate (show 0 < ε/2 by positivity)
      ?_ ?_ z hz) (half_lt_self hε)
    · intro t
      rw [Pi.sub_apply, l, l, ← dist_eq_norm]
      exact (dist_triangle_left _ _ (f t)).trans (by linarith [(hN m hm).1 t,(hN n hn).1 t])
    · intro t
      rw [Pi.sub_apply, r, r, ← dist_eq_norm]
      exact (dist_triangle_left _ _ (g t)).trans (by linarith [(hN m hm).2 t,(hN n hn).2 t])
  obtain ⟨V,hV,h⟩ := limit_regular hU hC
  refine ⟨V,hV,fun t => ?_,fun t => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto_at (left_mem t))
      (hf.tendsto_at t) (Eventually.of_forall fun n => l n t)
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto_at (right_mem t))
    (hg.tendsto_at t) (Eventually.of_forall fun n => r n t)

end
end Theory.ModularStrip
