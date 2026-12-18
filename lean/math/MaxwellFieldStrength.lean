import math.MaxwellPropagation

/-!
# Field strengths defined directly as covariant alternating tensors
-/
namespace Theory.CurvedMaxwell
noncomputable section
open Matrix Real Retarded MaxwellPotential Hyperbolic
open scoped ContDiff
open Poynting Electrodynamics Sum

open Set Filter Topology
open CauchyEvolution
variable {X : Type} [MetricSpace X]

namespace Geometry
variable (G : Geometry X) {s r : G.Current} {a : ℝ} {d c : X → Flux}
  {u v : ℝ × X → Flux}

def Covariant (U : X → TensorField) :=
  ∀ i k p, (G.patch i).e.symm p ∈ (G.patch k).e.source →
    U i p = (spacetimeJac (G.J i k p.2))ᵀ * U k (liftSpace (G.φ i k) p) *
      spacetimeJac (G.J i k p.2)

structure FieldStrength (s : G.Current) (a : ℝ) (d : X → Flux) (U : X → TensorField) :
    Prop where
  gluing : G.Covariant U
  maxwell : ∀ i, Laws (G.patch i).F (G.patch i).l (s.j i) (s.ρ i) (U i)
  initial : ∀ i x, U i (a,x) = G.tensor i (extendData d) (a,x)

/-- Decode a field at a single point using the corresponding reference chart. -/
def decode (U : X → TensorField) (q : ℝ × X) : Flux :=
  let C := G.patch q.2
  let y := C.e q
  let V := U q.2 y
  (G.coord q.2 y.2).symm (electricFlux (C.F.Z y) (C.F.W y) V, magneticFlux V)

variable {U V : X → TensorField}

theorem decode_at (U : X → TensorField) (q : ℝ × X)
    (h : ∀ i p, (U i p)ᵀ = -U i p) :
    G.tensor q.2 (G.decode U) ((G.patch q.2).e q) = U q.2 ((G.patch q.2).e q) := by
  let i := q.2
  let C := G.patch i
  let y := C.e q
  have hq : q ∈ C.e.source := (C.source q).mpr (G.covers _)
  have e : G.read i (G.decode U) y =
      (electricFlux (C.F.Z y) (C.F.W y) (U i y),magneticFlux (U i y)) := by
    rw [read,show (G.patch i).e.symm y = q from C.e.left_inv hq]
    exact (G.coord i y.2).apply_symm_apply _
  have a : eval3 (G.D i (G.decode U)) y =
      electricFlux (C.F.Z y) (C.F.W y) (U i y) := congrArg Prod.fst e
  have b : eval3 (G.B i (G.decode U)) y = magneticFlux (U i y) := congrArg Prod.snd e
  change G.tensor i (G.decode U) y = U i y
  rw [tensor,field,pairField,eval_apply3,a,b]
  exact reconstruct (C.F.inv y) (h i y)

theorem decode_all (c : G.Covariant U) (h : ∀ i p, (U i p)ᵀ = -U i p) (i) :
    G.tensor i (G.decode U) = U i := by
  funext p
  let q := (G.patch i).e.symm p
  have hq : q ∈ (G.patch q.2).e.source := (Patch.source _ _).mpr (G.covers _)
  rw [G.tensor_change i q.2 p hq,c i q.2 p hq,
    show liftSpace (G.φ i q.2) p = (G.patch q.2).e q from rfl,G.decode_at U q h]

theorem field_iff : G.FieldStrength s a d U ↔
    ∃ u, G.Solution s a d u ∧ ∀ i, G.tensor i u = U i := by
  constructor
  · intro h
    have e := G.decode_all h.gluing (fun i => (h.maxwell i).skew)
    refine ⟨G.decode U,⟨fun i => by rw [e]; exact h.maxwell i,fun x => ?_⟩,e⟩
    have l : (a,x) ∈ (G.patch x).e.source := (Patch.source _ _).mpr (G.covers _)
    have t := (G.tensor_eq_iff x ((G.patch x).e (a,x)) (G.decode U) (extendData d)).mp
      (by rw [e]; exact h.initial x _)
    rw [(G.patch x).e.left_inv l] at t
    exact t
  rintro ⟨w,hw,e⟩
  refine ⟨?_,fun i => by rw [← e]; exact hw.1 i,?_⟩
  · intro i k p h
    rw [← e,← e,G.tensor_change i k p h]
  intro i x
  rw [← e,G.tensor_eq_iff]
  exact hw.2 _

theorem unique_tensor (H : G.Cauchy) (s : G.Current) (a d) :
    G.Admissible s a d ↔ ∃! U, G.FieldStrength s a d U := by
  constructor
  · intro hd
    obtain ⟨w,hw,uniq⟩ := (G.unique_solution H s a d).mp hd
    refine ⟨fun i => G.tensor i w,G.field_iff.mpr ⟨w,hw,fun _ => rfl⟩,?_⟩
    intro V hv
    obtain ⟨v,hv,e⟩ := G.field_iff.mp hv
    rw [uniq v hv] at e
    exact funext fun i => (e i).symm
  rintro ⟨U,hu,_⟩
  obtain ⟨w,hw,_⟩ := G.field_iff.mp hu
  exact (G.propagate (G.evolution hw)).mp hw

theorem tensor_speed (H : G.Cauchy) (p : ℝ × X)
    (hu : G.FieldStrength s a d U) (hv : G.FieldStrength r a c V)
    (src : ∀ q ∈ H.S.shadow a p, G.CurrentEqual s r q)
    (base : ∀ x, (a,x) ∈ H.S.shadow a p → d x = c x)
    (i) (hp : p ∈ (G.patch i).e.source) :
    U i ((G.patch i).e p) = V i ((G.patch i).e p) := by
  obtain ⟨u,eu,hu⟩ := G.field_iff.mp hu
  obtain ⟨v,ev,hv⟩ := G.field_iff.mp hv
  rw [← hu,← hv]
  exact G.field_speed H p eu ev src base i hp

theorem constraints (h : G.FieldStrength s a d U) (i : X) :
    div (G.D i (G.decode U)) = s.ρ i ∧ div (G.B i (G.decode U)) = 0 := by
  have m := h.maxwell i
  rw [← G.decode_all h.gluing (fun k => (h.maxwell k).skew) i,
    tensor,tensor_iff (fun p => ((G.patch i).pos p).ne')] at m
  exact ⟨m.gauss,m.closed⟩


end Geometry

end
end Theory.CurvedMaxwell
