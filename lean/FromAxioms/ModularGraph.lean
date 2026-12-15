import FromAxioms.ModularStrip
import FromAxioms.Stone

/-!
# The adjoint graph of vacuum vectors

A pair p stands for (AΩ, A*Ω). Its complex scalar multiplication is
conjugated in the second component. The two edge values for p and q are
the two orders of A* and the translate of B in a vacuum expectation.
-/

namespace FromAxioms.ModularGraph
noncomputable section
open Stone ModularStrip Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} (U : Flow E)

def KMS (p q : E × E) : Prop :=
  Boundary (fun t => ⟪p.1,U.U t q.1⟫_ℂ) (fun t => ⟪U.U t q.2,p.2⟫_ℂ)

def scale (c : ℂ) (p : E × E) := (c • p.1, conj c • p.2)

def words (v : J → E × E) : Submodule ℝ (E × E) :=
  span ℝ {p | ∃ c i, p = scale c (v i)}

def graph (v : J → E × E) : Submodule ℝ (E × E) :=
  (words v).topologicalClosure

theorem generator_mem (v : J → E × E) (i : J) : v i ∈ graph v := by
  apply (words v).le_topologicalClosure
  exact subset_span ⟨1,i,by simp [scale]⟩

variable {U} {p q r : E × E}

theorem KMS.add_left (h : KMS U p r) (k : KMS U q r) : KMS U (p+q) r := by
  simpa only [KMS, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right] using
    Boundary.add h k

theorem KMS.add_right (h : KMS U p q) (k : KMS U p r) : KMS U p (q+r) := by
  simpa only [KMS, Prod.fst_add, Prod.snd_add, map_add, inner_add_left, inner_add_right] using
    Boundary.add h k

theorem KMS.scale_left (h : KMS U p q) (c : ℂ) : KMS U (scale c p) q := by
  simpa only [KMS, scale, inner_smul_left, inner_smul_right, smul_eq_mul] using
    Boundary.scale h (conj c)

theorem KMS.scale_right (h : KMS U p q) (c : ℂ) : KMS U p (scale c q) := by
  simpa only [KMS, scale, map_smul, inner_smul_left, inner_smul_right, smul_eq_mul,
    starRingEnd_self_apply] using Boundary.scale h c

theorem scale_real (c : ℝ) (p : E × E) : scale (c : ℂ) p = c • p := by
  simp [scale, Complex.coe_smul]
  rfl

theorem on_words (v : J → E × E) (H : ∀ i j, KMS U (v i) (v j))
    (hp : p ∈ words v) (hq : q ∈ words v) : KMS U p q := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a,i,rfl⟩ := h
    apply KMS.scale_left
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨b,j,rfl⟩ := h
      exact (H i j).scale_right b
    | zero => simpa [KMS] using Boundary.const (0 : ℂ)
    | add _ _ _ _ h k => exact h.add_right k
    | smul c x _ h => rw [← scale_real]; exact h.scale_right _
  | zero => simpa [KMS] using Boundary.const (0 : ℂ)
  | add _ _ _ _ h k => exact h.add_left k
  | smul c x _ h => rw [← scale_real]; exact h.scale_left _

theorem uniform {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n t, ‖f t - u n t‖ ≤ b n) :
    TendstoUniformly u f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn t
  rw [dist_eq_norm]
  exact (h n t).trans_lt hn

omit [InnerProductSpace ℂ E] in
theorem norm_diff {a : ℕ → E} {x : E} (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => ‖x - a n‖) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds (x := x)).sub ha).norm

theorem limit_left {a : ℕ → E × E} (ha : Tendsto a atTop (𝓝 p))
    (h : ∀ n, KMS U (a n) q) : KMS U p q := by
  apply Boundary.limit h
  · refine uniform (b := fun n => ‖p.1 - (a n).1‖ * ‖q.1‖)
      (by simpa using (norm_diff ha.fst_nhds).mul_const ‖q.1‖) (fun n t => ?_)
    rw [← inner_sub_left]
    simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (p.1 - (a n).1) (U.U t q.1)
  · refine uniform (b := fun n => ‖q.2‖ * ‖p.2 - (a n).2‖)
      (by simpa using (norm_diff ha.snd_nhds).const_mul ‖q.2‖) (fun n t => ?_)
    rw [← inner_sub_right]
    simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (U.U t q.2) (p.2 - (a n).2)

theorem limit_right {a : ℕ → E × E} (ha : Tendsto a atTop (𝓝 q))
    (h : ∀ n, KMS U p (a n)) : KMS U p q := by
  apply Boundary.limit h
  · refine uniform (b := fun n => ‖p.1‖ * ‖q.1 - (a n).1‖)
      (by simpa using (norm_diff ha.fst_nhds).const_mul ‖p.1‖) (fun n t => ?_)
    rw [← inner_sub_right, ← map_sub]
    simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) p.1 (U.U t (q.1 - (a n).1))
  · refine uniform (b := fun n => ‖q.2 - (a n).2‖ * ‖p.2‖)
      (by simpa using (norm_diff ha.snd_nhds).mul_const ‖p.2‖) (fun n t => ?_)
    rw [← inner_sub_left, ← map_sub]
    simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (U.U t (q.2 - (a n).2)) p.2

theorem extend (v : J → E × E) (H : ∀ i j, KMS U (v i) (v j))
    (hp : p ∈ graph v) (hq : q ∈ graph v) : KMS U p q := by
  obtain ⟨x,hx,px⟩ := mem_closure_iff_seq_limit.mp (show p ∈ closure (words v : Set _) from hp)
  obtain ⟨y,hy,qy⟩ := mem_closure_iff_seq_limit.mp (show q ∈ closure (words v : Set _) from hq)
  exact limit_left px fun i => limit_right qy fun j => on_words v H (hx i) (hy j)

end
end FromAxioms.ModularGraph
