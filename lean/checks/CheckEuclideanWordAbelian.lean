import math.EuclideanWordAbelian

/-!
# Checks for the Fourier dictionary between Wilson's U(1) theory and the flux model
-/

open Filter Topology
open Theory.EuclideanWord Theory.EuclideanWord.Abelian Theory.EuclideanWord.Flux
  Theory.CyclicDictionary

/-- Wilson's transfer kernel in angle variables. -/
example (β : ℝ) (hb : 0 ≤ β) (θ φ : ℝ) :
    (wstep β hb).K (θ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)) =
      Real.exp (β * (Real.cos (φ - θ) - 1)) :=
  wstep_K β hb θ φ

/-- The flux form of the transfer matrix: the Fourier mode `m` is multiplied by the Bessel
ratio `I_m(β)/I_0(β)`. -/
example (β : ℝ) (hb : 0 ≤ β) (m : ℤ) :
    (wsample β hb).T (ContinuousMap.toLp (E := ℂ) 2 (wstep β hb).μ ℂ (AddCircle.fourier m)) =
      (Theory.EuclideanWord.Bessel.r β m.natAbs : ℂ) •
        ContinuousMap.toLp (E := ℂ) 2 (wstep β hb).μ ℂ (AddCircle.fourier m) :=
  T_fourier β hb m

/-- An exact dictionary: the Fourier series matches the vacua and intertwines every letter. -/
example (β : ℝ) (hb : 0 ≤ β) :
    Dictionary (u1 β hb 1).letters (wsample β hb).letters (u1 β hb 1).Ω (wsample β hb).Ω
      (fourierU β hb) :=
  dictionary β hb

/-- Wilson's tables are the flux model's tables. -/
example (β : ℝ) (hb : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n) (w : List (Symbol ℝ)) :
    (wilson β hb).table (spread n w) = (u1 β hb n).table w :=
  wilson_spread β hb hn w

/-- Wilson's tables converge to the continuum theory. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 ≤ β k) (hn1 : ∀ k, 1 ≤ n k)
    (hτ : 0 ≤ τ) (hβ : Tendsto β atTop atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ)) (w : List (Symbol ℝ)) :
    Tendsto (fun k => (wilson (β k) (hβ0 k)).table (spread (n k) w)) atTop
      (𝓝 ((u1Limit τ hτ).table w)) :=
  wilson_tendsto hβ0 hn1 hτ hβ hn w

/-- Wilson's two-probe tables obey the area law in the continuum limit. -/
example (β : ℕ → ℝ) (n : ℕ → ℕ) (τ : ℝ) (hβ0 : ∀ k, 0 ≤ β k) (hn1 : ∀ k, 1 ≤ n k)
    (hτ : 0 ≤ τ) (hβ : Tendsto β atTop atTop)
    (hn : Tendsto (fun k => (n k : ℝ) / β k) atTop (𝓝 τ)) (x y : ℝ) :
    Tendsto (fun k => (wilson (β k) (hβ0 k)).table (spread (n k) [some y, some x])) atTop
      (𝓝 ((1/4 + Real.exp (-τ) * Real.cos (x - y) / 8 : ℝ) : ℂ)) :=
  wilson_area hβ0 hn1 hτ hβ hn x y

#print axioms Theory.EuclideanWord.Abelian.kernel_eq
#print axioms Theory.EuclideanWord.Abelian.wstep_K
#print axioms Theory.EuclideanWord.Abelian.transfer_eq
#print axioms Theory.EuclideanWord.Abelian.wrp
#print axioms Theory.EuclideanWord.Abelian.eigen_eq
#print axioms Theory.EuclideanWord.Abelian.kfun_fourier
#print axioms Theory.EuclideanWord.Abelian.T_fourier
#print axioms Theory.EuclideanWord.Abelian.probe_fourier
#print axioms Theory.EuclideanWord.Abelian.A_fourier
#print axioms Theory.EuclideanWord.Abelian.U_single
#print axioms Theory.EuclideanWord.Abelian.U_vac
#print axioms Theory.EuclideanWord.Abelian.U_T
#print axioms Theory.EuclideanWord.Abelian.U_A
#print axioms Theory.EuclideanWord.Abelian.dictionary
#print axioms Theory.EuclideanWord.Abelian.tables_agree
#print axioms Theory.EuclideanWord.Abelian.table_spread
#print axioms Theory.EuclideanWord.Abelian.u1_spread
#print axioms Theory.EuclideanWord.Abelian.wilson_spread
#print axioms Theory.EuclideanWord.Abelian.wilson_tendsto
#print axioms Theory.EuclideanWord.Abelian.wilson_area
