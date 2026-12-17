import FromAxioms.LightFrontMotion

/-!
# Entire matrix coefficients of exponential vectors

Each scalar pairing with an exponential vector is entire along affine
complex lines. First compute on coherent vectors, then use uniform
approximation on bounded discs. This identifies the state space of a
cut with the entire symmetric Fock subspace.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open ScalarCoherent ScalarPlane Metric

abbrev Bosons := Fock One
def symmetricSpace := ScalarCoherent.space (normalized (H:=One))

theorem normal_mem (x : One) : normalized x ∈ symmetricSpace :=
  (embed (normalized (H:=One)) x).property

theorem normal_one (x : One) : ‖normalized x‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),gaussian,
    show -(⟪x,x⟫_ℂ + ⟪x,x⟫_ℂ)/2 + ⟪x,x⟫_ℂ = 0 by ring]
  simp

theorem exponential_bound (x : One) : ‖exponential x‖ = Real.exp (‖x‖^2/2) := by
  have e : ⟪x,x⟫_ℂ = ↑(‖x‖^2) := by
    rw [inner_self_eq_norm_sq_to_K,ofReal_pow];rfl
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),exponential_gram,e,← ofReal_exp,RCLike.re_to_complex,
    ofReal_re,Real.exp_half]

private theorem analytic_span (x y : One) {v : Bosons}
    (h : v ∈ Submodule.span ℂ (range (normalized (H:=One)))) :
    Differentiable ℂ (fun z : ℂ => ⟪v,exponential (x + z • y)⟫_ℂ) := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a,rfl⟩ := hw
    simp only [normalized,inner_smul_left,exponential_gram,inner_add_right,inner_smul_right]
    fun_prop
  | zero => simp
  | add _ _ _ _ l r =>
    simp only [inner_add_left]
    exact l.add r
  | smul c _ _ j => simpa only [inner_smul_left] using j.const_mul (conj c)

theorem coefficient_entire {v : Bosons} (h : v ∈ symmetricSpace) (x y : One) :
    Differentiable ℂ (fun z : ℂ => ⟪v,exponential (x + z • y)⟫_ℂ) := by
  obtain ⟨u,hu,l⟩ := mem_closure_iff_seq_limit.mp
    (show v ∈ closure (Submodule.span ℂ (range (normalized (H:=One))) : Set Bosons) from h)
  intro p
  let B := Real.exp ((‖x‖ + (1+‖p‖)*‖y‖)^2/2)
  have bd (z : ℂ) (hz : z ∈ ball p 1) : ‖exponential (x + z • y)‖ ≤ B := by
    have e : ‖z‖ ≤ 1 + ‖p‖ :=
      (norm_le_norm_sub_add z p).trans (add_le_add (by
        rw [← dist_eq_norm];exact (mem_ball.mp hz).le) le_rfl)
    rw [exponential_bound]
    unfold B
    apply Real.exp_le_exp.mpr
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_smul];gcongr)
  have conv : TendstoUniformlyOn (fun n z => ⟪u n,exponential (x + z • y)⟫_ℂ)
      (fun z => ⟪v,exponential (x + z • y)⟫_ℂ) atTop (ball p 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have a : Tendsto (fun n => ‖v-u n‖*B) atTop (𝓝 0) := by
      simpa using (ModularGraph.norm_diff l).mul_const B
    filter_upwards [a.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_eq_norm,← inner_sub_left]
    exact ((norm_inner_le_norm (𝕜:=ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (bd z hz) (norm_nonneg _))).trans_lt hn
  exact (conv.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n =>
    (analytic_span x y (hu n)).differentiableOn) isOpen_ball).differentiableAt
      (ball_mem_nhds _ one_pos)

theorem complex_line {v : Bosons} (h : v ∈ symmetricSpace) (x y : One)
    (k : ∀ r : ℝ, ⟪v,normalized (x + r • y)⟫_ℂ = 0) (z : ℂ) :
    ⟪v,normalized (x + z • y)⟫_ℂ = 0 := by
  let f := fun a : ℂ => ⟪v,exponential (x + a • y)⟫_ℂ
  have d : AnalyticOnNhd ℂ f univ := fun a _ => (coefficient_entire h x y).analyticAt a
  have b : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) univ := fun _ _ => analyticAt_const
  have e : (0:ℂ) ∈ closure ({w | f w = 0} \ {0}) := by
    have l : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    refine mem_closure_of_tendsto l ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have i := k r
    rw [normalized,inner_smul_right,mul_eq_zero] at i
    refine ⟨?_,ofReal_ne_zero.mpr (ne_of_gt hr)⟩
    change f r = 0
    unfold f
    rw [coe_smul]
    exact i.resolve_left (exp_ne_zero _)
  have g := d.eqOn_of_preconnected_of_mem_closure b isPreconnected_univ (mem_univ _) e
    (mem_univ z)
  change ⟪v,exponential (x + z • y)⟫_ℂ = 0 at g
  rw [normalized,inner_smul_right,g,mul_zero]

end
end FromAxioms.LightFront
