import FromAxioms.Stone
import FromAxioms.StoneMultiplier

/-!
# Time evolution by continuous spectral calculus

The two bounded operators R and B parametrize the graph by (Rv, Bv).
In the functional calculus they are multiplication by r and b. Define
the group on the dense range of R, prove the group law on the range of
R², then use the closed graph of the generator to recover the full domain.
-/
namespace FromAxioms.StoneSpectral

open Stone StoneMultiplier Complex
open scoped InnerProductSpace
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Model (X E : Type*) [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  calcOp : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)
  cont : Continuous calcOp
  r : C(X, ℂ)
  b : C(X, ℂ)
  real : RealRatio r b
  dense : DenseRange (calcOp r)

variable (M : Model X E)

abbrev R := M.calcOp M.r
abbrev B := M.calcOp M.b
abbrev P (t : ℝ) := M.calcOp (mode M.r M.b t)

theorem modulus (t : ℝ) (x : E) : ‖P M t x‖ = ‖R M x‖ := by
  have h : star (P M t) * P M t = star (R M) * R M := by
    simp only [P, R, ← map_star, ← map_mul, mode_star]
  have h' := congrArg (fun L : E →L[ℂ] E => ⟪x, L x⟫_ℂ) h
  simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h'
  have hs : ‖P M t x‖ ^ 2 = ‖R M x‖ ^ 2 := by exact_mod_cast h'
  nlinarith [norm_nonneg (P M t x), norm_nonneg (R M x)]

def evolution (t : ℝ) : E →L[ℂ] E :=
  (P M t).toLinearMap.extendOfNorm (R M).toLinearMap

theorem on_range (t : ℝ) (x : E) : evolution M t (R M x) = P M t x := by
  apply LinearMap.extendOfNorm_eq (f := (P M t).toLinearMap) (e := (R M).toLinearMap) M.dense
  exact ⟨1, fun y => by rw [one_mul]; exact (modulus M t y).le⟩

theorem norm_evolution (t : ℝ) (x : E) : ‖evolution M t x‖ = ‖x‖ := by
  refine M.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [on_range, modulus]

theorem identity_time (x : E) : evolution M 0 x = x := by
  refine M.dense.induction_on x (isClosed_eq (by fun_prop) continuous_id) ?_
  intro v
  rw [on_range]
  simp only [P, mode_zero]

theorem add_time (s t : ℝ) (x : E) :
    evolution M (s+t) x = evolution M s (evolution M t x) := by
  refine (M.dense.comp M.dense (R M).continuous).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  have hc : P M t (R M v) = R M (P M t v) := by
    simp only [P, R, ← mul_apply_eq_comp, ← map_mul, mul_comm (mode _ _ _)]
  simp only [Function.comp_apply]
  rw [on_range, on_range, hc, on_range]
  simp only [P, ← mul_apply_eq_comp, ← map_mul, mode_mul]

def unitaryTime (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := evolution M t
  invFun := evolution M (-t)
  left_inv x := by rw [← add_time, neg_add_cancel, identity_time]
  right_inv x := by rw [← add_time, add_neg_cancel, identity_time]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := norm_evolution M t

theorem strong (x : E) : Continuous (fun t => unitaryTime M t x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨v, hv⟩ := M.dense.exists_dist_lt x (show 0 < ε / 3 by positivity)
  have hc : Continuous (fun s => unitaryTime M s (R M v)) := by
    change Continuous (fun s => evolution M s (R M v))
    simp_rw [on_range]
    exact (M.cont.comp (continuous_mode M.r M.b)).clm_apply continuous_const
  obtain ⟨δ, hd, hh⟩ := Metric.continuous_iff.mp hc t (ε/3) (by positivity)
  refine ⟨δ, hd, fun s hs => ?_⟩
  have h := dist_triangle4 (unitaryTime M s x) (unitaryTime M s (R M v))
    (unitaryTime M t (R M v)) (unitaryTime M t x)
  rw [(unitaryTime M s).isometry.dist_eq, (unitaryTime M t).isometry.dist_eq,
    dist_comm (R M v) x] at h
  exact h.trans_lt (by change dist x (M.calcOp M.r v) + _ + dist x (M.calcOp M.r v) < ε
                       linarith [hh s hs])

def flow : Flow E where
  U := unitaryTime M
  zero := identity_time M
  add := add_time M
  strong := strong M

theorem core (x : E) :
    HasDerivAt (fun t => (flow M).U t (R M (R M x))) (-I • B M (R M x)) 0 := by
  let L : C(X,ℂ) →L[ℂ] (E →L[ℂ] E) :=
    ⟨M.calcOp.toAlgHom.toLinearMap, M.cont⟩
  let V := ((ContinuousLinearMap.apply ℂ E x).comp L).restrictScalars ℝ
  have hd := V.hasFDerivAt.comp_hasDerivAt 0 (derivative M.r M.b M.real)
  change HasDerivAt (fun t => M.calcOp (mode M.r M.b t * M.r) x)
    (M.calcOp ((-I) • (M.r * M.b)) x) 0 at hd
  simp only [mul_comm M.r M.b, map_smul, map_mul, smul_apply,
    mul_apply_eq_comp] at hd
  change HasDerivAt (fun t => evolution M t (R M (R M x))) _ _
  simp_rw [on_range]
  exact hd

theorem graph (v : E) : (R M v, B M v) ∈ (generator (flow M)).graph := by
  have closed : IsClosed ((generator (flow M)).graph : Set (E × E)) :=
    (self_adjoint (flow M)).isClosed
  refine M.dense.induction_on v (closed.preimage ((R M).continuous.prodMk (B M).continuous)) ?_
  intro x
  let y : (generator (flow M)).domain := ⟨R M (R M x), (core M x).differentiableAt⟩
  exact (LinearPMap.mem_graph_iff _).mpr ⟨y, rfl,
    smul_right_injective E (neg_ne_zero.mpr I_ne_zero) ((at_zero (flow M) y).unique (core M x))⟩

/-- A spectral parametrization covering the graph determines the generator. -/
theorem realizes {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (cover : ∀ x : A.domain, ∃ v, R M v = x.val ∧ B M v = A x) :
    generator (flow M) = A := by
  symm
  apply maximal hA (symmetric (flow M))
  have h (x : A.domain) :
      ∃ y : (generator (flow M)).domain, y.val = x.val ∧ generator (flow M) y = A x := by
    obtain ⟨v, hv, hb⟩ := cover x
    have hg := graph M v
    rw [hv, hb] at hg
    exact (LinearPMap.mem_graph_iff _).mp hg
  constructor
  · intro v hv
    obtain ⟨y, hy, _⟩ := h ⟨v, hv⟩
    exact (show y.val = v from hy) ▸ y.property
  · intro x y he
    obtain ⟨z, hz, hzx⟩ := h x
    rw [← hzx, show z = y from Subtype.ext (hz.trans he)]

end
end FromAxioms.StoneSpectral
