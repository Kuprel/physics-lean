import math.MaxwellNaturality
import math.CauchyAtlas

/-!
# A spatial atlas in orthogonal time coordinates
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
open CauchyEvolution
variable {X : Type} [MetricSpace X]

/-- The spatial coordinates on each chart range over ℝ³. One can
reparametrize an open coordinate ball for this purpose. -/
structure Patch (X : Type) [MetricSpace X] where
  space : OpenPartialHomeomorph X Space
  onto : space.target = univ
  F : Frame
  l : Scalar
  smooth : ContDiff ℝ ∞ l
  pos : ∀ p, 0 < l p

namespace Patch

variable (C O : Patch X)

def e : OpenPartialHomeomorph (ℝ × X) Event :=
  (OpenPartialHomeomorph.refl ℝ).prod C.space

theorem target : C.e.target = univ := by
  rw [e,OpenPartialHomeomorph.prod_target,C.onto]
  exact univ_prod_univ

theorem in_target (p) : p ∈ C.e.target := C.target.symm ▸ mem_univ p

theorem in_source (p) : C.e.symm p ∈ C.e.source := C.e.map_target (C.in_target p)

theorem space_mem (x) : x ∈ C.space.target := C.onto.symm ▸ mem_univ x

theorem source (p : ℝ × X) : p ∈ C.e.source ↔ p.2 ∈ C.space.source :=
  ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem time (p) : (C.e p).1 = p.1 := rfl
theorem inv_time (p) : (C.e.symm p).1 = p.1 := rfl

def change : Transition := O.space ∘ C.space.symm

theorem lift_change (p) : liftSpace (C.change O) p = O.e (C.e.symm p) := rfl

theorem overlap {p : Event} (hp : C.e.symm p ∈ O.e.source) :
    ∀ᶠ q in 𝓝 p, C.e.symm q ∈ O.e.source :=
  (C.e.symm.continuousAt (C.in_target p)).eventually (O.e.open_source.eventually_mem hp)

def g (p) := spacetime (C.l p) (C.F.Z p)

end Patch

/-- Frame, metric and smooth structure only. Each spatial point indexes
a patch containing it. -/
structure Geometry (X : Type) [MetricSpace X] where
  patch : X → Patch X
  covers : ∀ x, x ∈ (patch x).space.source
  smooth : ∀ i k x, (patch i).space.symm x ∈ (patch k).space.source →
    ContDiffAt ℝ ∞ ((patch i).change (patch k)) x
  conformal : ∀ i k p, (patch i).e.symm p ∈ (patch k).e.source →
    (patch i).l p = (patch k).l ((patch k).e ((patch i).e.symm p))
  spatial : ∀ i k p, (patch i).e.symm p ∈ (patch k).e.source →
    let J := jac ((patch i).change (patch k)) p.2
    metric ((patch i).F.Z p) =
      Jᵀ * metric ((patch k).F.Z ((patch k).e ((patch i).e.symm p))) * J

theorem space_basis (v : Space) : v = ∑ i, v i • unit i := by
  ext i
  simp [Finset.sum_apply,unit,Pi.single_apply]

theorem jac_chain {φ ψ : Transition} {x : Space}
    (h : ContDiffAt ℝ ∞ φ x) (k : ContDiffAt ℝ ∞ ψ (φ x)) :
    jac (ψ ∘ φ) x = jac ψ (φ x) * jac φ x := by
  ext i j
  rw [jac,of_apply,fderiv_comp x (k.differentiableAt (by simp))
    (h.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    space_basis (fderiv ℝ φ x (unit j)),map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    Matrix.mul_apply,jac,of_apply,mul_comm]

namespace Geometry
variable (G : Geometry X)

abbrev φ (i k) := (G.patch i).change (G.patch k)
def J (i k x) := jac (G.φ i k) x

theorem invertible (i k x) (h : (G.patch i).space.symm x ∈ (G.patch k).space.source) :
    (G.J i k x).det ≠ 0 :=
  metric_nonsingular ((G.patch i).F.inv (0,x)) ((G.patch k).F.inv _)
    (G.spatial i k (0,x) ((Patch.source _ _).mpr h))

theorem cocycle (i k r x) (h : (G.patch i).space.symm x ∈ (G.patch k).space.source)
    (l : (G.patch i).space.symm x ∈ (G.patch r).space.source) :
    G.J i r x = G.J k r (G.φ i k x) * G.J i k x := by
  have c := (G.patch i).space.symm.continuousAt ((G.patch i).space_mem x)
  have e : G.φ i r =ᶠ[𝓝 x] G.φ k r ∘ G.φ i k := by
    filter_upwards [c.eventually ((G.patch k).space.open_source.eventually_mem h)] with y hy
    simp only [φ,Patch.change,Function.comp_apply,(G.patch k).space.left_inv hy]
  have v : (G.patch k).space.symm (G.φ i k x) ∈ (G.patch r).space.source := by
    simpa only [φ,Patch.change,Function.comp_apply,(G.patch k).space.left_inv h] using l
  rw [J,J,J,← jac_chain (G.smooth i k x h) (G.smooth k r _ v)]
  simp only [jac,e.fderiv_eq]

theorem metric_germ (i k) (p) (h : (G.patch i).e.symm p ∈ (G.patch k).e.source) :
    ∀ᶠ q in 𝓝 p, MetricChange (G.patch i).F (G.patch k).F (G.φ i k)
      (orientation (G.J i k p.2)) q := by
  have hx := ((G.patch k).source _).mp h
  filter_upwards [(G.patch i).overlap (G.patch k) h,
    orientation_local (p:=p) (G.smooth i k _ hx) (G.invertible i k _ hx)] with q hq he
  refine ⟨G.spatial i k q hq,?_⟩
  rw [J,← he,orientation_spec]

end Geometry


end
end Theory.CurvedMaxwell
