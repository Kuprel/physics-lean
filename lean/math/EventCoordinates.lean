import math.EventLocal

/-!
# Why one landmark per dimension suffices locally

If every direction changes some individual reading, the differentials
of the readings span the dual. A basis selects exactly the required
number of events. The inverse function theorem then produces a local
chart from those readings.
-/

namespace Theory.EventGeometry
noncomputable section
open Set Filter Topology Module
open scoped ContDiff

variable {E : Type*} {D : Table E} {p : E}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

theorem Patch.rechart [CompleteSpace V] (C : Patch D p V) {f : E → W}
    (s : SmoothAt D p f) (L : V ≃L[ℝ] W)
    (d : HasFDerivAt (f ∘ C.write) (L : V →L[ℝ] W) (C.read p)) : LocalTest D p f := by
  have g := (C.smooth_iff (f := f)).mp s
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have a := g.hasStrictFDerivAt' d hn
  let u := g.localInverse d hn
  have u0 : u (f p) = C.read p := by
    simpa only [Function.comp_apply,C.base] using g.localInverse_apply_image d hn
  have us : ContDiffAt ℝ ∞ u (f p) := by
    simpa only [Function.comp_apply,C.base] using g.to_localInverse d hn
  apply local_iff.mpr
  refine ⟨⟨f,C.write ∘ u,s,?_,?_,?_,?_⟩,rfl⟩
  · rw [← C.write_nhds,tendsto_map'_iff]
    simpa only [Function.comp_apply,C.base] using g.continuousAt.tendsto
  · apply Plot.comp _ us
    rw [u0]
    exact C.plot
  · filter_upwards [C.left, C.continuous.eventually a.eventually_left_inverse] with x hx he
    change C.write (C.read x) = x at hx
    change u (f (C.write (C.read x))) = C.read x at he
    rw [hx] at he
    exact (congrArg C.write he).trans hx
  · have right : ∀ᶠ y in 𝓝 ((f ∘ C.write) (C.read p)), f (C.write (u y)) = y :=
      a.eventually_right_inverse
    rw [Function.comp_apply,C.base] at right
    exact right

theorem dual_basis [FiniteDimensional ℝ V] (A : E → Dual ℝ V)
    (sep : ∀ x, (∀ a, A a x = 0) → x = 0) :
    ∃ (a : Fin (finrank ℝ V) → E) (L : V ≃L[ℝ] Readings (finrank ℝ V)),
      ∀ x i, L x i = A (a i) x := by
  classical
  have span : ⊤ ≤ Submodule.span ℝ (range A) := by
    apply ge_of_eq
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    exact hx (sep x (fun a => h (A a) (mem_range_self a)))
  let b := Basis.ofSpan span
  let _ := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans
    Subspace.dual_finrank_eq)
  let B := b.reindex e
  have mem (i : Fin (finrank ℝ V)) : B i ∈ range A := by
    rw [show B i = b (e.symm i) from Basis.reindex_apply b e i]
    exact Basis.ofSpan_subset span (mem_range_self _)
  choose a eq using mem
  let L := (evalEquiv ℝ V).trans B.dualBasis.equivFun
  refine ⟨a,L.toContinuousLinearEquiv,fun x i => ?_⟩
  rw [eq]
  exact B.dualBasis_equivFun _ i

namespace Patch
variable (C : Patch D p V)

def differential (a : E) := fderiv ℝ (fun x => D (C.write x) a) (C.read p)

theorem detects_iff : Detects D p ↔ ∀ v, (∀ a, C.differential a v = 0) → v = 0 := by
  constructor
  · intro h v hv
    have e := h (C.tangentEquiv v) hv
    exact C.tangentEquiv.injective (e.trans (map_zero _).symm)
  · intro h v hv
    obtain ⟨x,rfl⟩ := C.tangentEquiv.surjective v
    exact (congrArg C.tangentEquiv (h x hv)).trans (map_zero _)

include C in
theorem finite_coordinates [FiniteDimensional ℝ V] (h : Detects D p) :
    Local D p (finrank ℝ V) := by
  obtain ⟨a,L,e⟩ := dual_basis (fun x => (C.differential x).toLinearMap) (C.detects_iff.mp h)
  refine ⟨a,C.rechart (f := EventGeometry.read D a) (read_smooth D a p) L ?_⟩
  have eq : (L : V →L[ℝ] Readings _) =
      ContinuousLinearMap.pi (fun i => C.differential (a i)) := by
    ext v i
    exact e v i
  rw [eq]
  exact hasFDerivAt_pi.mpr (fun i => ((C.plot (a i)).differentiableAt (by simp)).hasFDerivAt)

end Patch

theorem local_criterion :
    Local D p n ↔ Nonempty (Patch D p (Readings n)) ∧ Detects D p := by
  refine ⟨fun h => ⟨h.patch,h.detects⟩,?_⟩
  rintro ⟨⟨C⟩,h⟩
  simpa only [Readings,finrank_pi,Fintype.card_fin] using C.finite_coordinates h

end
end Theory.EventGeometry
