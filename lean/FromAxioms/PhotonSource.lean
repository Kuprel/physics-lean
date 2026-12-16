import FromAxioms.PhysicalSources
import FromAxioms.PhotonFromStability

/-!
# What the source predicates determine about a free photon

A22 is a bound on spectra. For a variational model each trial energy,
including a common vacuum offset, must majorize some spectral energy.
This comparison is weaker than requiring trials to be eigenstates.
-/
namespace FromAxioms.PhotonSource
noncomputable section
open SourceNode PhotonEnergy PhotonStability PhotonFromStability Set Filter Topology

variable {G : Type*} {s : G → Set ℝ} {M g b d u v : ℝ}

/-- The same generator has to work for all trials. -/
theorem coefficients (floor : A22 s) (gen : G) (vac : ℝ)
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

/-- One neutral pair with a positive inverse-square signal and a screen
that has no net effect on the source contribution. -/
def pair : StaticTest Unit Unit where
  pair := ()
  sourceCharge := fun _ => 0
  probeCharge := fun _ => 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius := fun _ => 1
  probeRadius := fun _ => 1
  bare := fun _ r => r⁻¹ ^ 2
  screened := fun _ _ r => r⁻¹ ^ 2
  admissible := fun _ _ _ => True

theorem neutral_pair : A23 pair ∧ A24 pair ∧ A25 pair ∧ A26 pair := by
  refine ⟨fun r _ => sq_nonneg _, ?_, ⟨2, by decide, 1, one_pos, 2, by norm_num, ?_⟩,
    ⟨1,one_pos,?_⟩⟩
  · simpa [pair, A24] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  · intro r hr
    change 1 ≤ r^2 * |r⁻¹ ^ 2|
    rw [abs_of_nonneg (sq_nonneg _), ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  · intro screen r _ _
    simp [pair, pow_two]

/-- Fix the same protocol, directed link and neutral-pair observations.
The two-vector sector is the sole generator in these examples. -/
def physics (u : ℝ) : Prop :=
  A19 (fun (_ : Bool) (_ _ : Unit) => 1) ∧
  A20 (fun (_ : Bool) (_ : Unit) => 1) ∧
  A21 (fun (_ : Bool) (_ : Unit) => 1) (fun _ _ => 1) ∧
  A22 (fun _ : Unit => range (energy 1 0 (-1) (-0) u 0)) ∧
  A23 pair ∧ A24 pair ∧ A25 pair ∧ A26 pair

theorem family (hu : 0 ≤ u) : physics u ∧ (lightMode 1 0 (-1) (-0) u 0 ↔ u = 0) := by
  have h := suffices_for_floor (g := 0) 1 hu (by norm_num)
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ => zero_le_one, ⟨1,one_pos,by simp⟩,
    fun _ => ⟨0, fun _ he => h _ he⟩, neutral_pair⟩, massless_iff h one_pos⟩

/-- A19–A26 admit both choices. A1–A18 concern independent operational
data which can be held fixed in this comparison. -/
theorem light_mode_undetermined :
    (physics 0 ∧ lightMode 1 0 (-1) (-0) 0 0) ∧
    (physics 1 ∧ ¬ lightMode 1 0 (-1) (-0) 1 0) :=
  ⟨⟨(family le_rfl).1, (family le_rfl).2.mpr rfl⟩,
   ⟨(family zero_le_one).1, fun h => one_ne_zero ((family zero_le_one).2.mp h)⟩⟩

end
end FromAxioms.PhotonSource
