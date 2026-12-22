import physics.ChargeSaddle
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A differentiable pressure bound sufficient for U31

Only the five coordinate lines through the central potential are needed.
The exponential sums use deviations from the prescribed densities, so the
desired slope of each upper bound is zero. No asymptotic equality is
needed away from the central potential.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real Topology

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {a : Potential} {ρ : ∀ N, B N → ℂ} {δ : ℝ} {P : Fin 5 → ℝ → ℝ}

def majorant (Q : ∀ N, B N → QuantumNumbers) (a : Potential) (P : Fin 5 → ℝ → ℝ) : Prop :=
  ∀ i, P i 0 = entropy ∧ HasDerivAt (P i) 0 0 ∧
    ∀ᶠ h in 𝓝 0, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ s : Finset (B N),
      shiftSum Q a i h s < growth (P i h + ε) N

theorem central_upper (p : majorant Q a P) : centerUpper Q a := by
  intro ε e
  have h := (p 0).2.2.self_of_nhds ε e
  simpa only [central,(p 0).1] using h

theorem tangent {F : ℝ → ℝ} (f : F 0 = entropy) (d : HasDerivAt F 0 0) (b : 0 < δ) :
    ∀ᶠ h in 𝓝 (0:ℝ), F h ≤ entropy+|h| * δ/4 := by
  filter_upwards [(hasDerivAt_iff_isLittleO.mp d).bound (by positivity : 0 < δ/4)] with h v
  simp only [f,smul_zero,sub_zero,Real.norm_eq_abs] at v
  linarith only [(abs_le.mp v).2]

theorem tilt_upper (p : majorant Q a P) : tiltUpper Q a := by
  intro δ b
  have k : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, P i h ≤ entropy+|h| * δ/4 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ s : Finset (B N),
        shiftSum Q a i h s < growth (P i h + ε) N :=
    eventually_all.mpr fun i => (tangent (p i).1 (p i).2.1 b).and (p i).2.2
  have n : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have e := (k.and (n.eventually k)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨h,⟨r,l⟩,w⟩ := (e.and self_mem_nhdsWithin).exists
  have z : 0 < h := w
  have y : 0 < h*δ/4 := by positivity
  refine ⟨h,z,?_⟩
  filter_upwards [eventually_all.mpr (fun i => ((r i).2 _ y).and ((l i).2 _ y))]
    with N m s i
  have v := (r i).1
  have u := (l i).1
  rw [abs_of_pos z] at v
  rw [abs_neg,abs_of_pos z] at u
  exact ⟨((m i).1 s).le.trans (growth_le (by linarith only [v]) _),
    ((m i).2 s).le.trans (growth_le (by linarith only [u]) _)⟩

def signedRate (Q : ∀ N, B N → QuantumNumbers) (a : Potential) (ρ : ∀ N, B N → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ z : ℂ, growth (entropy-ε) N < ‖z‖ ∧
    HasSum (fun v : B N => (growth (bias a N (Q N v)) N:ℂ) * ρ N v) z

theorem partial_lower (p : signedRate Q a ρ) : indexLower Q a ρ := by
  intro ε e
  filter_upwards [p ε e] with N w
  obtain ⟨z,u,v⟩ := w
  exact (v.norm.eventually (lt_mem_nhds u)).exists

theorem from_pressure (f : localFinite Q) (p : ∀ N v, ‖ρ N v‖ ≤ 1)
    (l : signedRate Q a ρ) (u : majorant Q a P) : adsBlackHoleDegeneracy Q :=
  from_tilts f p (partial_lower l) (central_upper u) (tilt_upper u)


theorem from_summable (s : ∀ N, 2 ≤ N →
      Summable (fun v : B N => growth (bias a N (Q N v)) N))
    (p : ∀ N v, ‖ρ N v‖ ≤ 1) (l : signedRate Q a ρ) (u : majorant Q a P) :
    adsBlackHoleDegeneracy Q := by
  apply from_pressure _ p l u
  apply finite_of_partition (a := a)
  intro N n
  exact ⟨_,fun t => (s N n).sum_le_tsum t (fun _ _ => (growth_pos _ _).le)⟩

end
end Theory.ChargeGrowth
