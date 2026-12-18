import physics.Axioms
import math.PhotonSource
import physics.StaticPowers
import math.PhotonFromStability

namespace Theory.PhotonSource
noncomputable section
open Axioms ExperimentalConditions PhotonEnergy PhotonStability PhotonFromStability Set Filter Topology

variable {G : Type*} {s : G → Set ℝ} {M g b d u v : ℝ}

/-- The same generator has to work for all trials. -/
theorem coefficients (floor : A26 s) (gen : G) (vac : ℝ)
    (trial : ∀ x, ∃ e ∈ s gen, e ≤ vac + energy M g b d u v x) (hm : 0 < M) :
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 ∧
      (lightMode M g b d u v ↔ u = 0) := by
  obtain ⟨l, hl⟩ := floor gen
  have bound : PremiseLinks.EnergyFloor (range (energy M g b d u v)) (l - vac) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨e, he, h⟩ := trial x
    linarith [show l ≤ e from hl he]
  obtain ⟨hb,hd,hv,hu,hg⟩ := restrictions bound
  exact ⟨hb,hd,hv,hu,hg,massless_iff bound hm⟩

theorem neutral_pair : E1 pair ∧ E2 pair ∧ E3 pair ∧ E4 pair :=
  StaticExperiments.inversePower_facts (k := 2) (by decide)

/-- Fix the same protocol, directed link and neutral-pair observations.
The two-vector sector is the sole generator in these examples. -/
def physics (u : ℝ) : Prop :=
  A22 (fun (_ : Bool) (_ _ : Unit) => 1) ∧
  A23 (fun (_ : Bool) (_ : Unit) => 1) ∧
  A24 (fun (_ : Bool) (_ : Unit) => 1) (fun _ _ => 1) ∧
  A26 (fun _ : Unit => range (energy 1 0 (-1) (-0) u 0)) ∧
  E1 pair ∧ E2 pair ∧ E3 pair ∧ E4 pair

theorem family (hu : 0 ≤ u) : physics u ∧ (lightMode 1 0 (-1) (-0) u 0 ↔ u = 0) := by
  have h := suffices_for_floor (g := 0) 1 hu (by norm_num)
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ => zero_le_one, ⟨1,one_pos,by simp⟩,
    fun _ => ⟨0, fun _ he => h _ he⟩, neutral_pair⟩, massless_iff h one_pos⟩

/-- A22–A27 and E1–E4 admit both choices. A1–A21 concern independent operational
data which can be held fixed in this comparison. -/
theorem light_mode_undetermined :
    (physics 0 ∧ lightMode 1 0 (-1) (-0) 0 0) ∧
    (physics 1 ∧ ¬ lightMode 1 0 (-1) (-0) 1 0) :=
  ⟨⟨(family le_rfl).1, (family le_rfl).2.mpr rfl⟩,
   ⟨(family zero_le_one).1, fun h => one_ne_zero ((family zero_le_one).2.mp h)⟩⟩
end
end Theory.PhotonSource
