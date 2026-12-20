import math.EventPatches

/-!
# Tangent directions and dimension before choosing a chart

A direction at an event is recorded by the rates of change of all
smooth real observables. A chart identifies the resulting vector space
with its model space. This proves that the rank read from the data is
the dimension in every regular realization.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {E : Type*} (D : Table E) (p : E)

abbrev Signal := {f : E → ℝ // SmoothAt D p f}

structure Path where
  run : ℝ → E
  through : run 0 = p
  plot : Plot D run 0

variable {D p}

def Path.rates (c : Path D p) (f : Signal D p) : ℝ := deriv (f.val ∘ c.run) 0

def directions (D : Table E) (p : E) : Submodule ℝ (Signal D p → ℝ) :=
  Submodule.span ℝ (range (Path.rates (D := D) (p := p)))

abbrev Tangent (D : Table E) (p : E) := ↥(directions D p)

def Path.velocity (c : Path D p) : Tangent D p :=
  ⟨c.rates,Submodule.subset_span (mem_range_self c)⟩

def dimension (D : Table E) (p : E) := Module.finrank ℝ (Tangent D p)

namespace Patch
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (C : Patch D p V) (B : Patch D p W)

def rates : V →ₗ[ℝ] (Signal D p → ℝ) where
  toFun v f := fderiv ℝ (f.val ∘ C.write) (C.read p) v
  map_add' u v := by funext f; simp
  map_smul' a v := by funext f; simp

theorem rates_injective : Function.Injective C.rates := by
  intro x y e
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  let s : Signal D p := ⟨f ∘ C.read,SmoothAt.comp (g := ⇑f) (f := C.read) C.smooth f.contDiff.contDiffAt⟩
  have he : s.val ∘ C.write =ᶠ[𝓝 (C.read p)] ⇑f := C.right.fun_comp f
  have a : fderiv ℝ (s.val ∘ C.write) (C.read p) = f :=
    he.fderiv_eq.trans f.fderiv
  have zero : fderiv ℝ (s.val ∘ C.write) (C.read p) (x-y) = 0 := by
    change C.rates (x-y) s = 0
    rw [map_sub,e,sub_self]
    rfl
  rwa [a] at zero

def vector (c : Path D p) := deriv (C.read ∘ c.run) 0

theorem path_rate (c : Path D p) :
    HasDerivAt (C.read ∘ c.run) (C.vector c) 0 :=
  ((C.smooth _ _ c.through c.plot).differentiableAt (by simp)).hasDerivAt

theorem rates_vector (c : Path D p) : C.rates (C.vector c) = c.rates := by
  funext f
  have d := (((C.smooth_iff (f := f.val)).mp f.property).differentiableAt (by simp)).hasFDerivAt
  have e : (C.read ∘ c.run) 0 = C.read p := by rw [Function.comp_apply,c.through]
  have k : HasFDerivAt (f.val ∘ C.write) (fderiv ℝ (f.val ∘ C.write) (C.read p))
      ((C.read ∘ c.run) 0) := by rw [e]; exact d
  have h : Tendsto c.run (𝓝 0) (near D p) := by simpa only [c.through] using c.plot.tendsto
  exact ((k.comp_hasDerivAt 0 (C.path_rate c)).congr_of_eventuallyEq
    ((C.left.comp_tendsto h).fun_comp f.val).symm).deriv.symm

def line (v : V) : Path D p where
  run := C.write ∘ (fun t : ℝ => C.read p + t • v)
  through := by simp
  plot := by
    apply Plot.comp _ (by fun_prop)
    simp only [zero_smul,add_zero]
    exact C.plot

theorem vector_line (v : V) : C.vector (C.line v) = v := by
  let a := fun t : ℝ => C.read p + t • v
  have da : HasDerivAt a v 0 := by
    simpa [a] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (C.read p))
  have ha : Tendsto a (𝓝 0) (𝓝 (C.read p)) := by
    simpa [a] using da.continuousAt.tendsto
  exact (da.congr_of_eventuallyEq (C.right.comp_tendsto ha)).deriv

theorem range_rates : LinearMap.range C.rates = directions D p := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have e := C.rates_vector (C.line v)
    rw [C.vector_line] at e
    rw [e]
    exact (C.line v).velocity.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact ⟨C.vector c,C.rates_vector c⟩

def tangentEquiv : V ≃ₗ[ℝ] Tangent D p :=
  (LinearEquiv.ofInjective C.rates C.rates_injective).trans
    (LinearEquiv.ofEq _ _ C.range_rates)

theorem velocity_eq (c : Path D p) : C.tangentEquiv (C.vector c) = c.velocity :=
  Subtype.ext (C.rates_vector c)

theorem line_velocity (v : V) : (C.line v).velocity = C.tangentEquiv v := by
  rw [← C.velocity_eq,C.vector_line]

include C in
theorem all_velocities (v : Tangent D p) : ∃ c : Path D p, c.velocity = v := by
  obtain ⟨a,rfl⟩ := C.tangentEquiv.surjective v
  exact ⟨C.line a,C.line_velocity a⟩

include C in
theorem rank : dimension D p = Module.finrank ℝ V := C.tangentEquiv.finrank_eq.symm

theorem change_vector (c : Path D p) : C.jac B (C.vector c) = B.vector c := by
  have d := ((C.change B).differentiableAt (by simp)).hasFDerivAt
  have e : (C.read ∘ c.run) 0 = C.read p := by rw [Function.comp_apply,c.through]
  have k : HasFDerivAt (B.read ∘ C.write) (C.jac B) ((C.read ∘ c.run) 0) := by
    rw [e]; exact d
  have h : Tendsto c.run (𝓝 0) (near D p) := by simpa only [c.through] using c.plot.tendsto
  exact ((k.comp_hasDerivAt 0 (C.path_rate c)).congr_of_eventuallyEq
    ((C.left.comp_tendsto h).fun_comp B.read).symm).deriv.symm

theorem change_tangent (v : V) : B.tangentEquiv (C.jac B v) = C.tangentEquiv v := by
  have e := C.change_vector B (C.line v)
  rw [C.vector_line] at e
  rw [e,B.velocity_eq,C.line_velocity]

end Patch
end
end Theory.EventGeometry
