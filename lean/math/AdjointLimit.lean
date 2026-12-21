import math.MassDecay
import math.UnsolvedTargets

/-!
# What a massive adjoint limit transfers

A connected two-point function may be extracted from several readings,
for example a two-point reading minus a product of one-point readings.
Only continuity in the product topology is used. This makes explicit
the link between the two kinds of observation in U29. Without a link
the correlation argument of the target could be unrelated to the
converging readings.
-/
namespace Theory.AdjointLimit
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology MassLaplace

variable {P B Test Pair : ℕ → Type*}
  {mass : ∀ N, B N → ℝ}
  {pureRead : ∀ N, P N → Test N → ℂ} {heavyRead : ∀ N, B N → Test N → ℂ}
  {corr : ∀ N, B N → Pair N → ℝ → ℂ}

/-- The same prescription is used at every mass, including the pure limit. -/
structure Readout (heavyRead : ∀ N, B N → Test N → ℂ)
    (corr : ∀ N, B N → Pair N → ℝ → ℂ) where
  extract : ∀ N, Pair N → ℝ → (Test N → ℂ) → ℂ
  continuous : ∀ N w t, 0 < t → Continuous (extract N w t)
  law : ∀ N b w t, 0 < t → corr N b w t = extract N w t (heavyRead N b)

variable (L : Readout heavyRead corr)

def Readout.limit (N : ℕ) (p : P N) (pureRead : ∀ N, P N → Test N → ℂ)
    (w : Pair N) (t : ℝ) := L.extract N w t (pureRead N p)

theorem comparison {N : ℕ} {b : ℕ → B N} {f : Test N → ℂ}
    (lim : ∀ u, Tendsto (fun j => heavyRead N (b j) u) atTop (𝓝 (f u)))
    (w : Pair N) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => corr N (b j) w t) atTop (𝓝 (L.extract N w t f)) := by
  have h : Tendsto (fun j => heavyRead N (b j)) atTop (𝓝 f) := tendsto_pi_nhds.mpr lim
  refine ((L.continuous N w t ht).continuousAt.tendsto.comp h).congr' ?_
  exact Eventually.of_forall fun _ => (L.law N _ _ t ht).symm

/-- Uniformity in the mass lets the exponential estimate survive the limit. -/
theorem transfer (h : UnsolvedTargets.massiveAdjointDecoupling mass pureRead heavyRead corr)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ p : P N, ∃ b : ℕ → B N, Tendsto (mass N ∘ b) atTop atTop ∧
      (∀ u, Tendsto (fun j => heavyRead N (b j) u) atTop (𝓝 (pureRead N p u))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ w, ∃ C t₀, 0 < C ∧ 0 < t₀ ∧
        decays (L.limit N p pureRead w) δ C t₀ := by
  obtain ⟨p,b,m,r,δ,d,g⟩ := h N hN
  refine ⟨p,b,m,r,δ,d,fun w => ?_⟩
  obtain ⟨C,t₀,c,q,z⟩ := g w
  exact ⟨C,t₀,c,q,limit_decay (F := fun j => corr N (b j) w)
    (fun t ht => comparison L r w (q.trans_le ht)) z⟩

theorem pure_gap (h : UnsolvedTargets.massiveAdjointDecoupling mass pureRead heavyRead corr)
    (ρ : ∀ N, P N → Pair N → Measure ℝ)
    (s : ∀ N p w, spectral (L.limit N p pureRead w) (ρ N p w)) (N : ℕ) (hN : 2 ≤ N) :
    ∃ p : P N, ∃ δ : ℝ, 0 < δ ∧ ∀ w, ρ N p w (Iio δ) = 0 := by
  obtain ⟨p,_,_,_,δ,d,g⟩ := transfer L h N hN
  exact ⟨p,δ,d,fun w => (s N p w).decay_iff.mpr (g w)⟩

include L in
/-- One common spectral edge with a probe-dependent mass threshold suffices.
The bounded prefactors come from convergence at t = 1 alone. -/
theorem decoupling_iff (mass : ∀ N, B N → ℝ) (pureRead : ∀ N, P N → Test N → ℂ)
    (ρ : ∀ N, B N → Pair N → Measure ℝ)
    (s : ∀ N b w, spectral (corr N b w) (ρ N b w)) :
    UnsolvedTargets.massiveAdjointDecoupling mass pureRead heavyRead corr ↔
      ∀ N, 2 ≤ N → ∃ p : P N, ∃ b : ℕ → B N, Tendsto (mass N ∘ b) atTop atTop ∧
        (∀ u, Tendsto (fun j => heavyRead N (b j) u) atTop (𝓝 (pureRead N p u))) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ w, ∀ᶠ j in atTop, ρ N (b j) w (Iio δ) = 0 := by
  constructor
  · intro h N hN
    obtain ⟨p,b,m,r,δ,d,g⟩ := h N hN
    refine ⟨p,b,m,r,δ,d,fun w => ?_⟩
    exact (common_rate (F := fun j => corr N (b j) w) (ρ := fun j => ρ N (b j) w)
      (fun j => s N (b j) w) (comparison L r w zero_lt_one)).mpr (g w)
  intro h N hN
  obtain ⟨p,b,m,r,δ,d,g⟩ := h N hN
  refine ⟨p,b,m,r,δ,d,fun w => ?_⟩
  exact (common_rate (F := fun j => corr N (b j) w) (ρ := fun j => ρ N (b j) w)
    (fun j => s N (b j) w) (comparison L r w zero_lt_one)).mp (g w)

end
end Theory.AdjointLimit
