import math.CompactDevices

/-!
# Invertibility from closed controls on a tested space

The state set need not be closed. Spanning bounded tests give a compact
closure of its image in any finite-dimensional chart. This suffices to
obtain compactness of a closed monoid of devices.
-/
namespace Theory.CompactDevices
open Set ModelOperations
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (O : Operations V) (c : V ≃ₗ[ℝ] W)

/-- Coordinate expression of every endomorphism, for an arbitrary chart. -/
def chartAction (c : V ≃ₗ[ℝ] W) : Module.End ℝ V →* (W →L[ℝ] W) where
  toFun f := LinearMap.toContinuousLinearMap
    (c.toLinearMap.comp (f.comp c.symm.toLinearMap))
  map_one' := by
    ext x
    exact c.apply_symm_apply x
  map_mul' f g := by
    ext x
    change c (f (g (c.symm x))) = c (f (c.symm (c (g (c.symm x)))))
    rw [c.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
theorem chart_eval (f : Module.End ℝ V) (x : V) : chartAction c f (c x) = c (f x) := by
  change c (f (c.symm (c x))) = c (f x)
  rw [c.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
theorem chart_faithful : Function.Injective (chartAction c) := by
  intro f g eq
  ext x
  apply c.injective
  rw [← chart_eval c, ← chart_eval c, eq]

omit [FiniteDimensional ℝ W] in
theorem compact_state_closure (tests : Submodule.span ℝ O.effects = ⊤) :
    IsCompact (closure (c '' O.states)) := by
  classical
  obtain ⟨v,hv,sv,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ O.effects
  let b := Module.Basis.mk ind (show ⊤ ≤ Submodule.span ℝ (range v) by rw [sv,tests])
  let ι := Fin (Module.finrank ℝ (Submodule.span ℝ O.effects))
  let readings : V ≃ₗ[ℝ] (ι → ℝ) := (Module.evalEquiv ℝ V).trans b.dualBasis.equivFun
  let recover := readings.symm.trans c
  have compact := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).image
    recover.toLinearMap.continuous_of_finiteDimensional
  apply compact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ compact.isClosed
  rintro _ ⟨x,hx,rfl⟩
  have bound (i : ι) : readings x i ∈ Icc (0:ℝ) 1 := by
    change b.dualBasis.equivFun (Module.evalEquiv ℝ V x) i ∈ _
    rw [b.dualBasis_equivFun]
    exact O.valid (b i) (by simpa [b] using hv i) hx
  refine ⟨readings x,⟨fun i => (bound i).1,fun i => (bound i).2⟩,?_⟩
  exact congrArg c (readings.symm_apply_apply x)

/-- If the available changes are closed in this chart, each of their
mathematical inverses is itself available. -/
theorem inverse_of_closed_tests (states : Submodule.span ℝ O.states = ⊤)
    (tests : Submodule.span ℝ O.effects = ⊤)
    (closed : IsClosed (chartAction c '' (O.changes : Set (Module.End ℝ V)))) :
    ∀ f ∈ O.changes, ∃ g ∈ O.changes, f * g = 1 ∧ g * f = 1 := by
  have span : Submodule.span ℝ (c '' O.states) = ⊤ := by
    change Submodule.span ℝ (c.toLinearMap '' O.states) = ⊤
    rw [← Submodule.map_span,states,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr c.surjective
  have total : Submodule.span ℝ (closure (c '' O.states)) = ⊤ :=
    top_unique (span ▸ Submodule.span_mono subset_closure)
  apply inverse_of_realization O (chartAction c) (chart_faithful c) states
  apply compact_of_closed (compact_state_closure O c tests) total closed
  rintro _ ⟨f,hf,rfl⟩
  have stable : MapsTo (chartAction c f) (c '' O.states) (c '' O.states) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x,moves O hf hx,(chart_eval c f x).symm⟩
  exact stable.closure (chartAction c f).continuous

end
end Theory.CompactDevices
