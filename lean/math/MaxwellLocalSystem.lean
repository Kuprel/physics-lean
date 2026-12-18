import math.MaxwellBundle

/-!
# The intrinsic Maxwell evolution law in local energy coordinates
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

variable (G : Geometry X)

/-- Current density in the spatial atlas. Charge and spatial current
are a scalar density and a vector density, respectively. -/
structure Current where
  j : X → Triplet
  ρ : X → Scalar
  smooth_j : ∀ i, Regular (j i)
  smooth_ρ : ∀ i, ContDiff ℝ ∞ (ρ i)
  current : ∀ i k p, (G.patch i).e.symm p ∈ (G.patch k).e.source →
    eval3 (j i) p = orientation (G.J i k p.2) • (G.J i k p.2).adjugate *ᵥ
      eval3 (j k) (liftSpace (G.φ i k) p)
  density : ∀ i k p, (G.patch i).e.symm p ∈ (G.patch k).e.source →
    ρ i p = |(G.J i k p.2).det| * ρ k (liftSpace (G.φ i k) p)

def localEq (s : G.Current) (i) (u) :=
  LocalEvolution (G.patch i).F (s.j i) (G.D i u) (G.B i u)

def law (s : G.Current) : Law (ℝ × X) Flux := fun p u =>
  ∀ i, p ∈ (G.patch i).e.source → G.localEq s i u ((G.patch i).e p)

theorem transfer_eq (s : G.Current) (i k p) (h : (G.patch i).e.symm p ∈ (G.patch k).e.source)
    (u) (e : G.localEq s k u (liftSpace (G.φ i k) p)) : G.localEq s i u p := by
  have hx := ((G.patch k).source _).mp h
  have hs : ContDiffAt ℝ ∞ (G.φ i k) p.2 := G.smooth i k _ hx
  refine naturality hs (G.metric_germ i k p h) ?_ ?_ (s.current i k p h) e
  · filter_upwards [(G.patch i).overlap (G.patch k) h,
      orientation_local (p:=p) hs (G.invertible i k _ hx)] with q hq eq
    rw [J,← eq]
    exact congrArg Prod.fst (G.read_change i k q hq u)
  filter_upwards [(G.patch i).overlap (G.patch k) h] with q hq
  exact congrArg Prod.snd (G.read_change i k q hq u)

theorem law_iff (s : G.Current) (k p) (h : p ∈ (G.patch k).e.source) (u) :
    G.law s p u ↔ G.localEq s k u ((G.patch k).e p) := by
  refine ⟨fun e => e k h,fun e i hi => ?_⟩
  apply G.transfer_eq s i k
  · rwa [(G.patch i).e.left_inv hi]
  rw [show liftSpace (G.φ i k) _ = _ from (G.patch i).lift_change (G.patch k) _,
    (G.patch i).e.left_inv hi]
  exact e

variable (S : Slicing (ℝ × X)) (ht : ∀ p, S.t p = p.1)

def chart (i : X) : Chart S Flux Six where
  e := (G.patch i).e
  time p _ := (ht p).symm
  frame p := (G.coord i p.2).trans ((G.patch i).F.energy p)
  A := (G.patch i).F.operator
  smooth := fun k a b => ((G.patch i).F.smooth_operator k a b).contDiffOn
  speed := (G.patch i).F.cone
  scale := (G.patch i).F.scaling
  symbol := fun p _ => (G.patch i).F.causal p

theorem chart_read (i) (u) :
    (G.chart S ht i).read u =
    join3 (apply3 (G.patch i).F.Z (G.D i u)) (apply3 (G.patch i).F.Z (G.B i u)) := by
  funext a p
  cases a with
  | inl k => exact congrFun (eval_apply3 (G.patch i).F.Z (G.D i u) p).symm k
  | inr k => exact congrFun (eval_apply3 (G.patch i).F.Z (G.B i u) p).symm k

theorem represents (s : G.Current) (i) :
    (G.chart S ht i).Represents (G.law s) ((G.patch i).F.forcing (s.j i)) := by
  intro p hp u
  rw [G.law_iff s i p hp,G.chart_read]
  let F := (G.patch i).F
  constructor
  · rintro ⟨hd,hb,l⟩
    refine ⟨?_,(F.evolution_at hd hb _).mp l⟩
    rintro (k|k)
    · exact F.regular_iff.mpr hd k
    exact F.regular_iff.mpr hb k
  rintro ⟨h,e⟩
  have hd : RegularAt (G.D i u) ((G.patch i).e p) := F.regular_iff.mp fun k => h (inl k)
  have hb : RegularAt (G.B i u) ((G.patch i).e p) := F.regular_iff.mp fun k => h (inr k)
  exact ⟨hd,hb,(F.evolution_at hd hb _).mpr e⟩

end Geometry

end
end Theory.CurvedMaxwell
