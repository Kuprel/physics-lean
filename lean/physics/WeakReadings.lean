import math.WeakReadings
import physics.ExperimentalConditions
import physics.LaboratorySpectra

namespace Theory
noncomputable section
open Matrix ExperimentalConditions YukawaSpectrum GaugeMasses Filter Topology
open scoped ComplexOrder

open WeakReadings

namespace WeakReadings

/-- Express the measured doublet in a special unitary frame and orient
the real weak drive. Both choices are constructed from the measurements. -/
theorem electroweak_parameters {vac : WeakDoublet.Vec} {w b : ℝ → ℝ} {F : Fin 3 → Vertex}
    (h : WeakSector vac w b F) :
    ∃ (v g g' s : ℝ) (U : WeakDoublet.Mat) (Y : Fin 3 → Mat 3), 0 < v ∧ 0 < g ∧
      s^2 = 1 ∧ Uᴴ * U = 1 ∧ U.det = 1 ∧
      U *ᵥ vac = WeakDoublet.vacuum ((v/Real.sqrt 2 : ℝ) : ℂ) ∧
      (∀ r, w (s*r) = g*r) ∧ (∀ r, b r = g'*r) ∧
      (∀ k x y, F k x y = x ⬝ᵥ (Y k *ᵥ y)) ∧
      Function.Injective (mass v (Y 0)) ∧ Function.Injective (mass v (Y 1)) ∧
      ∃ (u : BasisPair (Y 0)) (d : BasisPair (Y 1)), (mixing u d)ᴴ * mixing u d = 1 := by
  obtain ⟨a,U,ha,hu,hd,read⟩ := orient_doublet vac h.vacuum
  obtain ⟨s,g,hs,hg,gw⟩ := orient_gain w h.weakGain h.coupled
  let v := a * Real.sqrt 2
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨u⟩ := svd (table (F 0))
  obtain ⟨d⟩ := svd (table (F 1))
  refine ⟨v,g,b 1,s,U,fun k => table (F k),hv,hg,hs,hu,hd,?_,gw,h.hyperGain,
    fun k => matrix (F k),distinct (h.quarks 0 (by decide)) hv,
    distinct (h.quarks 1 (by decide)) hv,u,d,(YukawaSpectrum.currents u d).2.2.2⟩
  have e : v/Real.sqrt 2 = a := mul_div_cancel_right₀ _ (by positivity)
  rw [e]
  exact read

theorem gauge_masses {vac : WeakDoublet.Vec} {w b : ℝ → ℝ} {F : Fin 3 → Vertex}
    (h : WeakSector vac w b F) :
    ∃ (v g g' s : ℝ) (U : WeakDoublet.Mat), 0 < v ∧ 0 < g ∧
      s^2 = 1 ∧ Uᴴ * U = 1 ∧ U.det = 1 ∧
      U *ᵥ vac = WeakDoublet.vacuum ((v / Real.sqrt 2 : ℝ) : ℂ) ∧
      (∀ r, w (s*r) = g*r) ∧ (∀ r, b r = g'*r) ∧
      ∀ x y z a, term g g' v x y (w3 g g' z a) (hyper g g' z a) =
        (mW g v ^ 2 * (x^2 + y^2) + mZ g g' v ^ 2 * z^2) / 2 := by
  obtain ⟨v,g,g',s,U,_,hv,hg,hs,hu,hd,read,wg,bg,_⟩ := electroweak_parameters h
  exact ⟨v,g,g',s,U,hv,hg,hs,hu,hd,read,wg,bg,mass_terms hg g' v⟩
end WeakReadings
open NeutralDecay InvisibleMixing

namespace WeakReadings
variable {n : ℕ} {s : Finset (Fin n)} {T : Vec n →ₗ[ℂ] Vec n}
    {M c : ℝ} {rate : ℝ → Fin n → Fin n → ℝ}

theorem neutral_decay_model (h : NeutralCounts s T M c rate) :
    (amplitudes T)ᴴ * amplitudes T = 1 ∧
    ∀ ε : ℝ, 0 < ε → ε < M → ∀ i j, rate ε i j =
      Complex.normSq (((amplitudes T)ᴴ * project s * amplitudes T) i j) * window M c ε := by
  refine ⟨unitary h.preserve,fun ε he hm i j => ?_⟩
  simpa only [isotropic onShell_axial] using h.counts ε he hm i j

theorem total_width (h : NeutralCounts s T M c rate) :
    Tendsto (fun ε => ∑ i, ∑ j, rate ε i j) (𝓝[>] 0) (𝓝 (s.card * width M c)) := by
  obtain ⟨hu,eq⟩ := neutral_decay_model h
  apply (InclusiveDecay.total_width s (amplitudes T) hu M c h.positive).congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < M from h.positive)] with ε he
  simp only [eq ε he.1 he.2,InclusiveDecay.inclusive]
end WeakReadings
end
end Theory
