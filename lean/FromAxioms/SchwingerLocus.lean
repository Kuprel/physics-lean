import FromAxioms.SchwingerWindows
import FromAxioms.SchwingerRefine

/-!
# A fixed configuration of distinct times in the support of the deficit

The localized products with uniform excess have centers converging to
one configuration. Any nonnegative product positive there dominates a
positive multiple of one of these localized products.
-/
namespace FromAxioms.SchwingerLocus
open Filter Topology Finset
open BulkDistribution (Plane Test)
open SmearFourth (Weak)
open SchwingerGrowth (Points tensor)
open SchwingerDefect (connected deficit)
noncomputable section
variable {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def Signal (x : Points 4) :=
  ∀ f : Fin 4 → Test, (∀ i z, 0 ≤ f i z) → (∀ i, 0 < f i (x i)) → connected ht f < 0

open Metric
open SchwingerRefine (Strong)

include ht in
theorem monotone (n : ℕ) (F G : Points 4 → ℝ) (C : ℝ) (b : ∀ y, G y ≤ C * F y) :
    deficit t n G ≤ C * deficit t n F := by
  unfold deficit
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b _) (by positivity)) (SchwingerDefect.bound ht _ _ _ _).1)
  exact le_of_eq (by ring)

theorem majorant (f g : Test) (x : Plane) {r : ℝ} (p : ∀ z, 0 ≤ f z)
    (b : 0 < f x) (u : ∀ z, dist z x < r → f x/2 < f z)
    (h : ∀ z, g z ≠ 0 → dist z x < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, g z ≤ C * f z := by
  have c := HasCompactSupport.intro (isCompact_closedBall x r)
    (show ∀ z ∉ closedBall x r, g z = 0 from fun z q =>
      by_contra fun m => q (mem_closedBall.mpr (h z m).le))
  obtain ⟨B,l⟩ := c.exists_bound_of_continuous g.continuous
  have d : 0 ≤ B/(f x/2) := div_nonneg ((norm_nonneg _).trans (l x)) (half_pos b).le
  refine ⟨_,d,fun z => ?_⟩
  by_cases e : g z = 0
  · rw [e]; exact mul_nonneg d (p z)
  have t := l z
  rw [Real.norm_eq_abs] at t
  refine ((le_abs_self _).trans t).trans ?_
  exact (div_mul_cancel₀ B (half_pos b).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (u z (h z e)).le d)

include hs in
theorem universal {x : Points 4} {γ : ℝ} (v : 0 < γ) (h : Strong ht γ x) : Signal ht x := by
  intro f p b
  have a (i : Fin 4) : ∃ r : ℝ, 0 < r ∧ ∀ z, dist z (x i) < r → f i (x i)/2 < f i z :=
    Metric.mem_nhds_iff.mp ((f i).continuous.continuousAt
      (Ioi_mem_nhds (half_lt_self (b i))))
  choose r d u using a
  obtain ⟨k,_,w⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨g,q,_,l,j⟩ := h _ (d k)
  choose C c e using fun i => majorant (f i) (g i) (x i) (p i) (b i) (u i)
    (fun z hz => (l i z hz).trans_le (w i (mem_univ i)))
  have m (y : Points 4) : tensor (fun i => ⇑(g i)) y ≤ (∏ i, C i) * tensor (fun i => ⇑(f i)) y := by
    unfold tensor
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => q i _) (fun i _ => e i _)
  have s := le_of_tendsto_of_tendsto' (SchwingerDefect.on_tensor ht hs g)
    ((SchwingerDefect.on_tensor ht hs f).const_mul (∏ i, C i)) (fun n => monotone ht n _ _ _ m)
  by_contra! n
  exact (v.trans (j.trans_le s)).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun i _ => c i) (neg_nonpos.mpr n))

theorem inside (b : SchwingerWindows.Window) (i : Fin 4) :
    tsupport ⇑(b.f i) ⊆ {z | b.start i ≤ z.1 ∧ z.1 ≤ b.start i + b.width i} := by
  refine closure_minimal (fun z h => b.located i z h) ?_
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)

include hs in
theorem centers : ∃ x : Points 4, StrictMono (fun i => (x i).1) ∧ Signal ht x ∧
    ∃ γ : ℝ, 0 < γ ∧ SchwingerRefine.Strong ht γ x := by
  obtain ⟨b,c,p,n⟩ := SchwingerWindows.detect ht hs
  obtain ⟨x,u,γ,v,h⟩ := SchwingerRefine.accumulate ht hs c p n
  refine ⟨x,?_,universal ht hs v h,γ,v,h⟩
  intro i j l
  exact (inside b i (u i)).2.trans_lt ((b.order i j l).trans_le (inside b j (u j)).1)

end
end FromAxioms.SchwingerLocus
