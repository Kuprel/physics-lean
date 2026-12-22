import math.EuclideanWordFluxArea

/-!
# Two-dimensional lattice gauge theory has a continuum limit
-/
namespace CheckEuclideanWordFlux
set_option autoImplicit false
open Theory Theory.EuclideanWord Theory.EuclideanWord.Flux Theory.EuclideanWord.Bessel
open Filter Topology SpatialSource

/-- The Fourier ratios `r β m = I_m(β)/I_0(β)` of the plaquette weight `exp (β (cos θ - 1))`
approach one at the rate `β (1 - r β m) → m²/2`. -/
example (m : ℕ) : Tendsto (fun β => β * (1 - r β m)) atTop (𝓝 ((m : ℝ) ^ 2 / 2)) :=
  D_tendsto m

/-- The U(1) transfer factor over `n` plaquettes tends to `exp (-τ m²/2)` when `n/β → τ`. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ : Tendsto β atTop atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ)) (m : ℕ) :
    Tendsto (fun k => r (β k) m ^ n k) atTop (𝓝 (Real.exp (-(τ * ((m : ℝ) ^ 2 / 2))))) :=
  u1_limit hβ hn m

/-- The SU(2) transfer factor of spin `j/2` tends to `exp (-τ j(j+2)/2)`. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ : Tendsto β atTop atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ)) (j : ℕ) :
    Tendsto (fun k => s (β k) j ^ n k) atTop
      (𝓝 (Real.exp (-(τ * ((j : ℝ) * (j + 2) / 2))))) :=
  su2_limit hβ hn j

/-- U(1) lattice gauge theory on a circle: every separated table converges to the table of
the continuum theory as the spacing is removed. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 ≤ β k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ))
    (w : List (Symbol ℝ)) :
    Tendsto (fun k => (u1 (β k) (hβ0 k) (n k)).table w) atTop (𝓝 ((u1Limit τ hτ).table w)) :=
  u1_tendsto hβ0 hτ hβ hn w

/-- U(1): every smooth compactly supported source has a converging response. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 ≤ β k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ))
    (J : Source ℝ) :
    Tendsto (fun k => Sample.sources (system _ (u1_cont (β k) (hβ0 k) (n k))).cyclic J)
      atTop (𝓝 (Sample.sources (system _ (u1Limit_cont τ hτ)).cyclic J)) :=
  u1_smooth hβ0 hτ hβ hn J

/-- SU(2) lattice gauge theory on a circle: every separated table converges. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 < β k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ))
    (w : List (Symbol ℝ)) :
    Tendsto (fun k => (su2 (β k) (hβ0 k) (n k)).table w) atTop
      (𝓝 ((su2Limit τ hτ).table w)) :=
  su2_tendsto hβ0 hτ hβ hn w

/-- SU(2): every smooth compactly supported source has a converging response. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 < β k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ))
    (J : Source ℝ) :
    Tendsto (fun k => Sample.sources (system _ (su2_cont (β k) (hβ0 k) (n k))).cyclic J) atTop
      (𝓝 (Sample.sources (system _ (su2Limit_cont τ hτ)).cyclic J)) :=
  su2_smooth hβ0 hτ hβ hn J

/-- Area law, U(1): two Wilson-loop probes two transfer steps apart are correlated through
`exp (-τ)`, the damping of one unit of flux over the area between them. -/
example (τ : ℝ) (hτ : 0 ≤ τ) (x y : ℝ) :
    (u1Limit τ hτ).table [some y, some x] =
      ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ) :=
  u1Limit_pair τ hτ x y

/-- Area law, SU(2): the fundamental flux has three times the U(1) damping exponent. -/
example (τ : ℝ) (hτ : 0 ≤ τ) (x y : ℝ) :
    (su2Limit τ hτ).table [some y, some x] =
      ((1/4 + Real.exp (-(3 * τ)) * Real.cos x * Real.cos y / 16 : ℝ) : ℂ) :=
  su2Limit_pair τ hτ x y

/-- The limiting area law is a limit of lattice tables: the two-probe U(1) lattice tables
converge to it. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 ≤ β k) (hτ : 0 ≤ τ)
    (hβ : Tendsto β atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ))
    (x y : ℝ) :
    Tendsto (fun k => (u1 (β k) (hβ0 k) (n k)).table [some y, some x]) atTop
      (𝓝 ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ)) := by
  rw [← u1Limit_pair τ hτ x y]
  exact u1_tendsto hβ0 hτ hβ hn _

#print axioms Theory.EuclideanWord.Bessel.c_nonneg
#print axioms Theory.EuclideanWord.Bessel.rec
#print axioms Theory.EuclideanWord.Bessel.D_tendsto
#print axioms Theory.EuclideanWord.Bessel.pow_limit
#print axioms Theory.EuclideanWord.Bessel.s_le
#print axioms Theory.EuclideanWord.Bessel.u1_limit
#print axioms Theory.EuclideanWord.Bessel.su2_limit
#print axioms Theory.EuclideanWord.Flux.diag_pos
#print axioms Theory.EuclideanWord.Flux.shift_adjoint
#print axioms Theory.EuclideanWord.Flux.probe_pos
#print axioms Theory.EuclideanWord.Flux.probe_norm
#print axioms Theory.EuclideanWord.Flux.tables_tendsto
#print axioms Theory.EuclideanWord.Flux.model_tendsto
#print axioms Theory.EuclideanWord.Flux.u1_tendsto
#print axioms Theory.EuclideanWord.Flux.u1_smooth
#print axioms Theory.EuclideanWord.Flux.su2_tendsto
#print axioms Theory.EuclideanWord.Flux.su2_smooth
#print axioms Theory.EuclideanWord.Flux.pair_eq
#print axioms Theory.EuclideanWord.Flux.u1_pair
#print axioms Theory.EuclideanWord.Flux.u1Limit_pair
#print axioms Theory.EuclideanWord.Flux.su2_pair
#print axioms Theory.EuclideanWord.Flux.su2Limit_pair

end CheckEuclideanWordFlux
