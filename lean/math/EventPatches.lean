import math.EventObservations

/-!
# Smooth structure from the observable functions

An observable is smooth at an event if it stays smooth on every
parametrization passing the profile tests. A local chart, when one
exists, is a consequence of these tests and local invertibility.
Charts are not part of the event type or of the probability input.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set
open scoped ContDiff

variable {E : Type*} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def SmoothAt (D : Table E) (p : E) (f : E → V) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → E) (x : X), u x = p → Plot D u x → ContDiffAt ℝ ∞ (f ∘ u) x

variable {D : Table E} {p : E} {f : E → V}

theorem smooth_reading (D : Table E) (p a : E) : SmoothAt D p (fun x => D x a) :=
  fun _ _ _ h => h a

theorem SmoothAt.comp (h : SmoothAt D p f) {g : V → W}
    (hg : ContDiffAt ℝ ∞ g (f p)) : SmoothAt D p (g ∘ f) := by
  intro X _ _ u x hx hu
  have a : ContDiffAt ℝ ∞ g ((f ∘ u) x) := by simpa [hx] using hg
  exact a.comp x (h u x hx hu)

/-- Concrete sufficient condition. Use a smooth function of finitely
many readings. The readings may be chosen separately on each patch. -/
theorem finite_readings {ι : Type} [Fintype ι] (a : ι → E) (g : (ι → ℝ) → V)
    (hg : ContDiffAt ℝ ∞ g (fun i => D p (a i))) :
    SmoothAt D p (fun x => g (fun i => D x (a i))) ∧
      Tendsto (fun x => g (fun i => D x (a i))) (near D p) (𝓝 (g (fun i => D p (a i)))) := by
  constructor
  · intro X _ _ u x hx hu
    subst p
    have U : ContDiffAt ℝ ∞ (fun y i => D (u y) (a i)) x := contDiffAt_pi.mpr fun i => hu (a i)
    exact hg.comp (f := fun y i => D (u y) (a i)) x U
  · have U : Tendsto (fun x i => D x (a i)) (near D p) (𝓝 (fun i => D p (a i))) :=
      tendsto_pi_nhds.mpr fun i => (near_iff D).mp tendsto_id (a i)
    exact hg.continuousAt.tendsto.comp U

structure Patch (D : Table E) (p : E) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  read : E → V
  write : V → E
  smooth : SmoothAt D p read
  continuous : Tendsto read (near D p) (𝓝 (read p))
  plot : Plot D write (read p)
  left : write ∘ read =ᶠ[near D p] id
  right : read ∘ write =ᶠ[𝓝 (read p)] id

namespace Patch
variable (C : Patch D p V) (B : Patch D p W)

@[simp] theorem base : C.write (C.read p) = p := by
  have h : ∀ᶠ x in @nhds E (topology D) p, C.write (C.read x) = x := C.left
  let _ := topology D
  exact h.self_of_nhds

theorem tendsto : Tendsto C.write (𝓝 (C.read p)) (near D p) := by
  simpa only [C.base] using C.plot.tendsto

theorem read_nhds : map C.read (near D p) = 𝓝 (C.read p) := by
  apply le_antisymm C.continuous
  calc
    _ = map C.read (map C.write (𝓝 (C.read p))) := by rw [map_map,map_congr C.right,map_id]
    _ ≤ _ := map_mono C.tendsto

theorem write_nhds : map C.write (𝓝 (C.read p)) = near D p := by
  apply le_antisymm C.tendsto
  calc
    _ = map C.write (map C.read (near D p)) := by rw [map_map,map_congr C.left,map_id]
    _ ≤ _ := map_mono C.continuous

theorem test {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → E} {x : X} (hx : u x = p) :
    Plot D u x ↔ Tendsto u (𝓝 x) (near D p) ∧ ContDiffAt ℝ ∞ (C.read ∘ u) x := by
  constructor
  · exact fun h => ⟨by simpa only [hx] using h.tendsto,C.smooth u x hx h⟩
  · rintro ⟨c,s⟩ a
    have h : Plot D C.write ((C.read ∘ u) x) := by rw [Function.comp_apply,hx]; exact C.plot
    apply ((h.comp s) a).congr_of_eventuallyEq
    exact ((C.left.comp_tendsto c).fun_comp (fun z => D z a)).symm

theorem smooth_iff {f : E → W} : SmoothAt D p f ↔ ContDiffAt ℝ ∞ (f ∘ C.write) (C.read p) := by
  refine ⟨fun h => h _ _ C.base C.plot,?_⟩
  intro h X _ _ u x hx hu
  obtain ⟨c,s⟩ := (C.test hx).mp hu
  have t : ContDiffAt ℝ ∞ (f ∘ C.write) ((C.read ∘ u) x) := by rw [Function.comp_apply,hx]; exact h
  exact (t.comp x s).congr_of_eventuallyEq ((C.left.comp_tendsto c).fun_comp f).symm

/-- Two independently recovered systems of coordinates are compatible. -/
theorem change : ContDiffAt ℝ ∞ (B.read ∘ C.write) (C.read p) :=
  B.smooth _ _ C.base C.plot

theorem backward : (C.read ∘ B.write) ∘ (B.read ∘ C.write) =ᶠ[𝓝 (C.read p)] id :=
  ((B.left.comp_tendsto C.tendsto).fun_comp C.read).trans C.right

def jac := fderiv ℝ (B.read ∘ C.write) (C.read p)

theorem jac_inverse (v : V) : B.jac C (C.jac B v) = v := by
  have a : DifferentiableAt ℝ (C.read ∘ B.write) ((B.read ∘ C.write) (C.read p)) := by
    simp only [Function.comp_apply,C.base]
    exact (B.change C).differentiableAt (by simp)
  have e := (C.backward B).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ a ((C.change B).differentiableAt (by simp)),fderiv_id] at e
  have eq := DFunLike.congr_fun e v
  simpa only [jac,ContinuousLinearMap.comp_apply,Function.comp_apply,C.base,
    ContinuousLinearMap.id_apply] using eq

def changeLinear : V ≃L[ℝ] W :=
  { C.jac B with
    invFun := B.jac C
    left_inv := C.jac_inverse B
    right_inv := B.jac_inverse C
    continuous_toFun := (C.jac B).continuous
    continuous_invFun := (B.jac C).continuous }

include C B in
theorem dimension_eq : Module.finrank ℝ V = Module.finrank ℝ W :=
  (C.changeLinear B).toLinearEquiv.finrank_eq

end Patch
end
end Theory.EventGeometry
