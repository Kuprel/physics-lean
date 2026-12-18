import math.MaxwellLocalSystem

/-!
# Global evolution of electric and magnetic flux densities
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

/-- Geometric input to propagation. The levels of the time function
are Cauchy, and short causal cones have a smooth time-separation
function with a causal conormal for the optical metric. -/
structure Cauchy where
  S : Slicing (ℝ × X)
  time : ∀ p, S.t p = p.1
  normal : ∀ x : ℝ × X, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 x,
    ∀ a, |a-S.t q| < δ → a ≠ S.t q →
      S.shadow a q ⊆ (G.patch x.2).e.source ∧
      Nonempty (NormalCone (G.patch x.2).F.cone a ((G.patch x.2).e q)
        ((G.patch x.2).e '' S.shadow a q))

def atlas (H : G.Cauchy) : Atlas H.S Flux Six where
  chart p := G.chart H.S H.time p.2
  covers p := ((G.patch p.2).source p).mpr (G.covers p.2)
  cones := H.normal

def system (H : G.Cauchy) (s : G.Current) : (G.atlas H).System (G.law s) where
  source p := (G.patch p.2).F.forcing (s.j p.2)
  smooth p i := ((G.patch p.2).F.smooth_forcing (s.smooth_j p.2) i).contDiffOn
  rep p := G.represents H.S H.time s p.2

def extendData (d : X → Flux) (q : ℝ × X) := d q.2

def dataD (i) (d : X → Flux) := atTime (G.D i (extendData d)) 0
def dataB (i) (d : X → Flux) := atTime (G.B i (extendData d)) 0

def SmoothInitial (d : X → Flux) := ∀ i, SmoothData (G.dataD i d) ∧ SmoothData (G.dataB i d)

def Admissible (s : G.Current) (a : ℝ) (d : X → Flux) :=
  G.SmoothInitial d ∧ ∀ i, Compatible a (G.dataD i d) (G.dataB i d) (s.j i) (s.ρ i)

def Evolves (s : G.Current) (a : ℝ) (d : X → Flux) (u : ℝ × X → Flux) :=
  (∀ p, G.law s p u) ∧ ∀ x, u (a,x) = d x

variable {s : G.Current} {a : ℝ} {d : X → Flux} {u : ℝ × X → Flux}

theorem smooth_initial (H : G.Cauchy) (hd : G.SmoothInitial d) (i) :
    (G.chart H.S H.time i).RegularData a (extendData d) := by
  have hD : Regular (G.D i (extendData d)) := regular_extend (hd i).1
  have hB : Regular (G.B i (extendData d)) := regular_extend (hd i).2
  intro k
  unfold Chart.trace
  rw [G.chart_read]
  cases k with
  | inl j =>
    exact ((smooth_apply3 (G.patch i).F.z hD j).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn
  | inr j =>
    exact ((smooth_apply3 (G.patch i).F.z hB j).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn

theorem solves (H : G.Cauchy) (s : G.Current) (a) (hd : G.SmoothInitial d) :
    ∃! u, G.Evolves s a d u := by
  have e (v) : G.Evolves s a d v ↔ Initial H.S (G.law s) a (extendData d) v := by
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro h ⟨t,x⟩ ht
      rw [H.time] at ht
      change t = a at ht
      subst t
      exact h x
    exact fun h x => h (a,x) (H.time _)
  simp_rw [e]
  exact (G.system H s).solve (fun p => G.smooth_initial H hd p.2)

end Geometry

end
end Theory.CurvedMaxwell
