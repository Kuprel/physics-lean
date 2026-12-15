import FromAxioms.ExchangeEquation
import FromAxioms.ExchangeFrames

/-!
# From frame-independent scalar solutions to coupling constraints

Here the common input is agreement on the measured amplitude in every
frame fixing the carrier momentum. Charge conservation and equality
of the gravitational couplings are conclusions. Neither is required to
construct the external poles or to separate the regular graph.
-/
namespace FromAxioms.ScalarExchange.Model
noncomputable section
open TreePoles HigherSpin Emission Filter Topology

/-- The amplitude is read from fields in each frame, without a diagram
prescription. Frames need only agree in the low-frequency regime. -/
structure Process (D : Model) (F : Vertex) (A : ℝ → ℝ → ℝ → ℂ) : Prop where
  observed : ∀ a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ W, (D.move a b).Solution F t W ∧
    A a b t = W.amplitude (D.move a b)
  invariant : ∀ a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), A a b t = A 0 0 t

variable {D : Model} {F : Vertex} {A : ℝ → ℝ → ℝ → ℂ}

/-- Every invariant process of the indicated spin has the full scattering
property. In particular there is no input about relative charges. -/
theorem Process.scattering (w : D.Process F A) (h : D.Channel) (hq : D.q = Gauge.q)
    (hh : D.hard ≠ 0) {j : ℕ} (r : Rule j D.q pol F) :
    Scattering j D.weights D.P D.hard A := by
  refine ⟨hh, w.invariant, ?_⟩
  intro a b
  let E := D.move a b
  have hc := D.move_channel a b h hq
  have hP : frame D.P a b = E.P := (D.move_P a b).symm
  have hE : E.Q = qUp := by change D.Q = _; rw [Q, hq, light]
  have hw : D.weights = E.weights := rfl
  have ha : D.hard = E.hard := (D.move_hard a b hq).symm
  rw [hP, ← hE, hw, ha]
  refine ⟨fun i => sign i, fun i => E.mass i, E.numerator F, E.internal F,
    E.kinematics hc, E.smooth F hc r, E.regular F hc r, E.residues F r, ?_⟩
  filter_upwards [w.observed a b, self_mem_nhdsWithin,
    (E.no_internal_pole hc).filter_mono nhdsWithin_le_nhds] with t hobs ht hd
  obtain ⟨W,hs,hval⟩ := hobs
  rw [hval, E.unique F hc (show 0 < t from ht).ne' hd hs, E.attachments]

theorem Process.charge (w : D.Process (Emission.photon pol) A)
    (h : D.Channel) (hq : D.q = Gauge.q) (hh : D.hard ≠ 0) :
    D.charge 0 + D.charge 1 = D.charge 2 + D.charge 3 := by
  have he : mink (vec D.q) pol = 0 := by rw [hq, light]; exact helicity.1
  have hs := w.scattering h hq hh (vector_rule he)
  have hc := TreePoles.constraints hs 0 0 rfl
  simp [Fin.sum_univ_four, Model.weights, sign, vec4_2, vec4_3] at hc
  apply Complex.ofReal_injective
  push_cast
  linear_combination -hc

theorem Process.equivalence (w : D.Process (Emission.gravity pol) A)
    (h : D.Channel) (hq : D.q = Gauge.q) (hh : D.hard ≠ 0)
    {E F' k θ g₁ g₂ : ℝ} (hE : 0 < E) (hF : 0 < F') (hk : k ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hp : D.P = momenta E F' k θ) (hg : D.charge = ![g₁,g₂,g₁,g₂]) :
    g₁ = g₂ := by
  have he : mink (vec D.q) pol = 0 := by rw [hq, light]; exact helicity.1
  have hs := TreePoles.invariant (w.scattering h hq hh (metric_rule he helicity.2))
  have hw : D.weights = HigherSpin.weights g₁ g₂ := by
    funext i
    fin_cases i <;> simp [Model.weights, sign, hg, HigherSpin.weights, vec4_2, vec4_3]
  rw [hp, hw] at hs
  exact Complex.ofReal_injective
    ((spin_two_equivalence_principle _ _ _ _ _ _ hE hF hk hθ).mp hs)


theorem process_of_invariance (h : D.Channel) (hq : D.q = Gauge.q)
    (hl : ∀ a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), D.process F a b t = D.process F 0 0 t) :
    D.Process F (D.process F) := by
  refine ⟨?_, hl⟩
  intro a b
  have hc := D.move_channel a b h hq
  filter_upwards [(D.move a b).realizable F hc] with t ht
  exact ⟨_, ht, rfl⟩

theorem examples_exist :
    electromagnetic.Process (Emission.photon pol)
      (electromagnetic.process (Emission.photon pol)) ∧
    gravitational.Process (Emission.gravity pol)
      (gravitational.process (Emission.gravity pol)) :=
  ⟨process_of_invariance (channel _) rfl examples.1.lorentz,
   process_of_invariance (channel _) rfl examples.2.lorentz⟩

end
end FromAxioms.ScalarExchange.Model
