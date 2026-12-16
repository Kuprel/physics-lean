import FromAxioms.NullResolventGraph
import FromAxioms.MidpointNullCut

/-!
# One-cut approximation suffices for the midpoint inequality

The positive integrands of the entropy and the entropy drop give
lower semicontinuity in the state vector. We thus need an upper
estimate only for the earliest cut. There is no common integrable
majorant assumption on the approximants. This is the finite-entropy
case of the approximation step in Faulkner, arXiv:2611.11920, §3.2.
-/
namespace FromAxioms.CutEntropy
open MeasureTheory Filter Topology Real
noncomputable section

theorem from_below {μ : Measure Param} {f : Param → ℝ} {F : ℕ → Param → ℝ}
    (i : Integrable f μ) (j : ∀ n, Integrable (F n) μ)
    (nn : ∀ r, 0 ≤ f r) (pos : ∀ n r, 0 ≤ F n r)
    (h : ∀ r, Tendsto (fun n => F n r) atTop (𝓝 (f r))) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, (∫ r, f r ∂μ) ≤ (∫ r, F n r ∂μ) + ε := by
  have lim : Tendsto (fun n => ∫ r, (f ⊓ F n) r ∂μ) atTop (𝓝 (∫ r, f r ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence f
      (.of_forall fun n => (i.inf (j n)).aestronglyMeasurable) _ i
    · apply ae_of_all
      intro r
      simpa only [min_self] using! (tendsto_const_nhds (x:=f r)).min (h r)
    filter_upwards with n
    apply ae_of_all
    intro r
    change ‖min (f r) (F n r)‖ ≤ f r
    rw [Real.norm_of_nonneg (le_min (nn r) (pos n r))]
    exact min_le_left _ _
  filter_upwards [lim.eventually (lt_mem_nhds (sub_lt_self _ p))] with n hn
  exact (sub_lt_iff_lt_add.mp (lt_of_lt_of_le hn (integral_mono (i.inf (j n)) (j n) inf_le_right))).le

namespace Graphs
variable {X E H : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : Graphs X E) (μ : Measure Param)

def entropy (x : X) (t : ℝ) := ∫ r, G.deficit x t r ∂μ

def FiniteAt (x : X) (h : ℝ) : Prop :=
  Integrable (G.deficit x (-h)) μ ∧ Integrable (G.deficit x 0) μ ∧
    Integrable (G.deficit x h) μ

variable {G μ} {x : X} {y : ℕ → X} {h ε : ℝ}

theorem lower_drop (hh : 0 ≤ h) (i : G.FiniteAt μ x h) (j : ∀ n, G.FiniteAt μ (y n) h)
    (lim : Tendsto y atTop (𝓝 x)) (hp : 0 < ε) :
    ∀ᶠ n in atTop, G.entropy μ x (-h) - G.entropy μ x h ≤
      G.entropy μ (y n) (-h) - G.entropy μ (y n) h + ε := by
  have nn (z : X) (r : Param) : 0 ≤ G.deficit z (-h) r - G.deficit z h r :=
    sub_nonneg.mpr (G.decreasing z (neg_le_self hh) r)
  have a := from_below (i.1.sub i.2.2) (fun n => (j n).1.sub (j n).2.2)
    (nn x) (fun n => nn (y n)) (fun r =>
      (((G.continuous (-h) r).sub (G.continuous h r)).continuousAt.tendsto.comp lim)) hp
  filter_upwards [a] with n hn
  simp only [Pi.sub_apply] at hn
  rw [integral_sub i.1 i.2.2,integral_sub (j n).1 (j n).2.2] at hn
  exact hn

/-- At a fixed separation, only the earliest relative entropy has
to be recovered from above by the regular states. -/
theorem approximate (hh : 0 ≤ h) (i : G.FiniteAt μ x h) (j : ∀ n, G.FiniteAt μ (y n) h)
    (lim : Tendsto y atTop (𝓝 x))
    (upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, G.entropy μ (y n) (-h) ≤ G.entropy μ x (-h)+δ)
    (reg : ∀ n, ∃ (A : Motion H) (z : H) (L : ℝ → ℝ),
      Nonempty (Motion.Regular A z (G.entropy μ (y n)) L h)) :
    Approximable H (G.entropy μ x) h := by
  intro ε he
  have lower := from_below i.2.1 (fun n => (j n).2.1) (G.nonneg x 0)
    (fun n => G.nonneg (y n) 0) (fun r => (G.continuous 0 r).continuousAt.tendsto.comp lim) he
  obtain ⟨n,hu,hm,hd⟩ := ((upper ε he).and (lower.and (lower_drop hh i j lim he))).exists
  obtain ⟨A,z,L,hr⟩ := reg n
  exact ⟨A,z,_,L,hr,hu,hm,hd⟩
end Graphs
end
end FromAxioms.CutEntropy
