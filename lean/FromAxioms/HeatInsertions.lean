import FromAxioms.HeatBoundary

/-!
# Independent complex times on either side of a bounded insertion

A weak holomorphy argument gives norm-holomorphic Hilbert vectors and
dual vectors. Evaluating one on the other after a bounded operator is
jointly holomorphic, including when the times vary simultaneously.
-/
namespace FromAxioms.HeatInsertions
open Filter Topology Complex HeatBoundary
open scoped InnerProductSpace
noncomputable section

section Morera
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem wedge (L : V →L[ℂ] ℂ) {f : ℂ → V} (c : Continuous f) (z w : ℂ) :
    L (wedgeIntegral z w f) = wedgeIntegral z w (fun t => L (f t)) := by
  have a : Continuous (fun x : ℝ => f (x+z.im*I)) := by fun_prop
  have b : Continuous (fun y : ℝ => f (w.re+y*I)) := by fun_prop
  rw [wedgeIntegral,wedgeIntegral,map_add,map_smul,L.intervalIntegral_comp_comm
    (a.intervalIntegrable _ _),L.intervalIntegral_comp_comm (b.intervalIntegrable _ _)]

theorem weak {ι : Type} (L : ι → V →L[ℂ] ℂ)
    (sep : ∀ x y, (∀ i, L i x = L i y) → x = y) {f : ℂ → V}
    (c : Continuous f) {s : Set ℂ} (u : IsOpen s)
    (h : ∀ i, DifferentiableOn ℂ (fun t => L i (f t)) s) : DifferentiableOn ℂ f s := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn u).mp
  refine ⟨fun z w hzw => sep _ _ (fun i => ?_),c.continuousOn⟩
  rw [map_neg,wedge _ c,wedge _ c]
  exact (h i).isConservativeOn z w hzw
end Morera

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
theorem variable_vector {X : Type} [TopologicalSpace X] {A : X → E → E} {v : X → E}
    (a : ∀ x y z, dist (A x y) (A x z) ≤ dist y z)
    (b : ∀ y, Continuous (fun x => A x y)) (c : Continuous v) :
    Continuous (fun x => A x (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [Metric.tendsto_nhds.mp (c.tendsto x) _ (half_pos p),
    Metric.tendsto_nhds.mp ((b (v x)).tendsto x) _ (half_pos p)] with y h k
  exact lt_of_le_of_lt (dist_triangle _ (A y (v x)) _)
    ((add_lt_add ((a y _ _).trans_lt h) k).trans_eq (add_halves _))

variable (F : HeatGenerator.Flow E) (U : Stone.Flow E)
  (b : ∀ s, ∀ x, ‖F.T s x‖ ≤ ‖x‖)

def incoming (x : E) (z : ℂ) := U.U z.re (F.T (-z.im) x)

def outgoing (x : E) (z : ℂ) : E →L[ℂ] ℂ :=
  innerSL ℂ (F.T (-z.im) (U.U (-z.re) x))

theorem incoming_cont (x : E) : Continuous (incoming F U x) :=
  variable_vector (A := fun z : ℂ => U.U z.re) (fun _ _ _ => (LinearIsometryEquiv.dist_map _ _ _).le)
    (fun y => (U.strong y).comp continuous_re) ((F.strong x).comp continuous_im.neg)

include b in
theorem outgoing_cont (x : E) : Continuous (outgoing F U x) := by
  apply (innerSL ℂ).continuous.comp
  exact variable_vector (A := fun z : ℂ => F.T (-z.im)) (fun z y w => by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact b _ _)
    (fun y => (F.strong y).comp continuous_im.neg) ((U.strong x).comp continuous_re.neg)

theorem left (x y : E) (z : ℂ) :
    outgoing F U x z y = HeatBoundary.value F U x y z :=
  F.symm _ _ _

theorem right (x y : E) (z : ℂ) :
    ⟪x,incoming F U y z⟫_ℂ = HeatBoundary.value F U x y z :=
  Stone.move U x _ _

variable [CompleteSpace E] (e : Stone.generator U = HeatGenerator.H F)

include e b in
theorem in_diff (x : E) : DifferentiableOn ℂ (incoming F U x) lower := by
  apply weak (innerSL ℂ) (fun _ _ h => ext_inner_left ℂ h) (incoming_cont F U x)
    (isOpen_lt continuous_im continuous_const)
  intro y
  simp_rw [innerSL_apply_apply,right]
  exact HeatBoundary.holomorphic F U e (fun s _ => b s) y x

include e b in
theorem out_diff (x : E) : DifferentiableOn ℂ (outgoing F U x) lower := by
  apply weak (ContinuousLinearMap.apply ℂ ℂ) (fun _ _ h => ContinuousLinearMap.ext h)
    (outgoing_cont F U b x) (isOpen_lt continuous_im continuous_const)
  intro y
  change DifferentiableOn ℂ (fun z => outgoing F U x z y) lower
  simp_rw [left]
  exact HeatBoundary.holomorphic F U e (fun s _ => b s) x y

def tube : Set (ℂ × ℂ) := HeatBoundary.lower ×ˢ HeatBoundary.lower

theorem open_tube : IsOpen tube :=
  (isOpen_lt continuous_im continuous_const).prod (isOpen_lt continuous_im continuous_const)

def amplitude (B : E →L[ℂ] E) (x y : E) (z : ℂ × ℂ) :=
  outgoing F U x z.1 (B (incoming F U y z.2))

variable (B : E →L[ℂ] E) (x y : E)

include e b in
theorem analytic : DifferentiableOn ℂ (amplitude F U B x y) tube := by
  have a : DifferentiableOn ℂ (fun z : ℂ × ℂ => outgoing F U x z.1) tube :=
    (out_diff F U b e x).comp differentiableOn_fst (fun _ h => h.1)
  have c : DifferentiableOn ℂ (fun z : ℂ × ℂ => incoming F U y z.2) tube :=
    (in_diff F U b e y).comp differentiableOn_snd (fun _ h => h.2)
  exact a.clm_apply (B.differentiable.comp_differentiableOn c)

omit [CompleteSpace E] in
include b in
theorem continuous : Continuous (amplitude F U B x y) :=
  ((outgoing_cont F U b x).comp continuous_fst).clm_apply
    (B.continuous.comp ((incoming_cont F U y).comp continuous_snd))

omit [CompleteSpace E] in
include b in
theorem bound {M : ℝ} (m : 0 ≤ M) (h : ∀ v, ‖B v‖ ≤ M*‖v‖) (z : ℂ × ℂ) :
    ‖amplitude F U B x y z‖ ≤ ‖x‖*(M*‖y‖) := by
  rw [amplitude,left,value,incoming]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine mul_le_mul_of_nonneg_left ((b _ _).trans ((h _).trans ?_)) (norm_nonneg _)
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (b _ _) m

omit [CompleteSpace E] in
theorem imaginary (s r : ℝ) :
    amplitude F U B x y (-(s:ℂ)*I,-(r:ℂ)*I) = ⟪F.T s x,B (F.T r y)⟫_ℂ := by
  simp [amplitude,outgoing,incoming,U.zero]

omit [CompleteSpace E] in
theorem real_time (s r : ℝ) :
    amplitude F U B x y (s,r) = ⟪x,U.U s (B (U.U r y))⟫_ℂ := by
  rw [amplitude,left,HeatBoundary.time]
  simp [incoming,F.zero]

end
end FromAxioms.HeatInsertions
