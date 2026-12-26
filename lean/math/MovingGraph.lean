import Mathlib
import math.Irreducible

/-!
# Continuity of projections from two cores

A family of closed subspaces has continuous projections if both the
subspaces and their orthogonal complements have dense families of
continuous sections. No norm continuity of the projections is needed.

For the relative Tomita graph the two sets of sections are provided by
fixed bounded operators from the algebra and its commutant acting on the
varying state vector. The argument takes place in the underlying real
Hilbert space, so it also applies to graphs of antilinear operators.
-/
namespace Theory.CutEntropy
open Topology Filter Set Metric
open scoped InnerProductSpace
noncomputable section
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

def Core (K : X → Submodule ℝ E) : Prop :=
  ∀ x, ∀ v ∈ K x, v ∈ closure {y | ∃ f : X → E, Continuous f ∧ (∀ a, f a ∈ K a) ∧ f x = y}

variable {K : X → Submodule ℝ E} [∀ x, (K x).HasOrthogonalProjection]

theorem Core.fixed (h : Core K) {x : X} {v : E} (hv : v ∈ K x) :
    Tendsto (fun a => (K a).starProjection v) (𝓝 x) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,⟨f,hf,mem,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (h x v hv) ε hε
  filter_upwards [(continuous_const.dist hf).continuousAt.tendsto.eventually
    (gt_mem_nhds hy)] with a ha
  rw [dist_comm,dist_eq_norm,← show (K a)ᗮ.starProjection v = v - (K a).starProjection v by
    rw [Submodule.starProjection_orthogonal];rfl]
  have he : (K a)ᗮ.starProjection (f a) = 0 := by
    rw [Submodule.starProjection_orthogonal,sub_apply,
      ContinuousLinearMap.id_apply,Submodule.starProjection_eq_self_iff.mpr (mem a),sub_self]
  rw [← sub_zero ((K a)ᗮ.starProjection v),← he,← map_sub]
  exact ((K a)ᗮ.norm_starProjection_apply_le _).trans_lt
    (by rw [← dist_eq_norm];exact ha)

theorem Core.projection (h : Core K) (k : Core (fun a => (K a)ᗮ)) (v : E) :
    Continuous (fun a => (K a).starProjection v) := by
  rw [continuous_iff_continuousAt]
  intro x
  let u := (K x).starProjection v
  let w := v-u
  have hu : u ∈ K x := by
    rw [show u = _ from (K x).starProjection_apply v]
    exact Subtype.property _
  have hw : w ∈ (K x)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have a := h.fixed hu
  have b := k.fixed (x:=x) hw
  have e := a.add ((tendsto_const_nhds (x:=w)).sub b)
  rw [sub_self,add_zero] at e
  refine e.congr fun z => ?_
  rw [Submodule.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,
    sub_sub_cancel,← map_add,show u+w = v from add_sub_cancel _ _]

theorem Core.evaluate (h : Core K) (k : Core (fun a => (K a)ᗮ))
    {v : X → E} (hv : Continuous v) : Continuous (fun x => (K x).starProjection (v x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have l := (h.projection k (v x)).continuousAt (x:=x)
  have u := (hv.continuousAt (x:=x)).sub (continuousAt_const (y:=v x))
  have v0 : Tendsto (fun z => ‖v z - v x‖) (𝓝 x) (𝓝 0) := by
    simpa using! u.norm.tendsto
  have a : Tendsto (fun z => (K z).starProjection (v z-v x)) (𝓝 x) (𝓝 0) :=
    squeeze_zero_norm (fun z => (K z).norm_starProjection_apply_le _) v0
  have b := a.add l.tendsto
  rw [zero_add] at b
  exact b.congr fun z => by rw [← map_add,sub_add_cancel]
end
end Theory.CutEntropy
