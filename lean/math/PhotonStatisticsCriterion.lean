import math.PhotonStatisticsBinary

/-!
# Exact compatibility of four count ratios with classical light

This is a test of the given readings. It makes no assertion about
unmeasured probabilities of a particular state. The constructive
direction gives normalized probabilities for all counts.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {ν : Measure ℝ} {P : ℕ → ℝ} {n m a b : ℕ}
open SymmetricMoments
variable {X Y U V : ℝ}

def reports (P : ℕ → ℝ) (m a b : ℕ) (X Y U V : ℝ) :=
  ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
    g * (data P (m-a)/data P (m-b)) = X ∧
    g * (data P (m+b)/data P (m+a)) = Y ∧
    h * (data P m/data P (m-b)) = U ∧
    h * (data P (m+b)/data P m) = V

def possible (m a b : ℕ) (X Y U V : ℝ) :=
  ∃ P : ℕ → ℝ, mixed P ∧ (∀ n, 0 < P n) ∧ HasSum P 1 ∧ reports P m a b X Y U V

theorem forced_reports (p : 0 < a) (q : a < b) (u : b < m)
    (x : 0 < X) (y : 0 < Y) (r : 0 < U) (s : 0 < V)
    (k : mixed P) (l : ∀ n, 0 < P n) (d : reports P m a b X Y U V) :
    accepts a b (X/Y) (U/V) := by
  obtain ⟨μ,f,g⟩ := lift k l
  refine (classification p q u x y r s).mp ⟨μ,f,?_⟩
  unfold readings
  simp_rw [g]
  exact d

theorem criterion (p : 0 < a) (q : a < b) (u : b < m)
    (x : 0 < X) (y : 0 < Y) (r : 0 < U) (s : 0 < V) :
    possible m a b X Y U V ↔ accepts a b (X/Y) (U/V) := by
  constructor
  · rintro ⟨_,k,l,_,d⟩
    exact forced_reports p q u x y r s k l d
  intro h
  obtain ⟨w,t,j,k,e,f⟩ := two_point (by exact_mod_cast p) (by exact_mod_cast q) h
  obtain ⟨μ,l,d⟩ := realizes_powers m j k t
  obtain ⟨P,Z,c,o,v,z,g⟩ := binary_counts m j k t
  have good := (table_iff l x y r s).mpr
    ⟨realize_spread d (q.trans u).le e j k,realize_spread d u.le f j k⟩
  have pair (i n) : data P i/data P n = moment μ i/moment μ n := by
    rw [g,g,d,d,div_div_div_cancel_right₀ z.ne']
  refine ⟨P,c,o,v,?_⟩
  unfold reports
  simp_rw [pair]
  exact good

end
end Theory.PhotonStatistics
