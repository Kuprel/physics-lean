import FromAxioms.RodCalibration
import FromAxioms.FreeAction

/-!
# One free particle in every inertial frame

All observers use the same c and mass parameter. The chosen action is
minus m c² times proper time on a straight segment. Recover the timelike
order from signals and calibrate the frames by comparing transverse rods.
The same Lorentz matrix then carries both the event differences and the
charges obtained by varying the endpoint. In momentum units the components
are (energy/c, momentum), so Wigner's mass parameter is m c.
-/

namespace FromAxioms.ParticleFrames
open Causality FreeAction RodCalibration SignalAccess Matrix
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Event := Space × ℝ
variable {m c : ℝ} {G : Subgroup (Equiv.Perm Event)} {send : Event → Event → Prop}

/-- Use the time coordinate first and measure it in units of length. -/
def coords (c : ℝ) (u : Event) := toCoords (stretch c u)

/-- The same conversion on the charge vector gives energy/c as its first entry. -/
theorem time_component (hc : 0 < c) (m : ℝ) (u : Event) :
    coords c (four m c u) 0 = energy m c u / c := by
  rw [coords, toCoords_zero, stretch_apply, energy]
  field_simp

theorem interval (c : ℝ) (u : Event) :
    Wigner.interval (coords c u) = ‖u.1‖^2 - (c * u.2)^2 := by
  rw [coords, interval_toCoords, ← minkC_eq, minkC_self, mul_pow]

/-- The parameters of the free action give the future, massive shell. -/
def onShell (hm : 0 < m) (hc : 0 < c) {u : Event} (hu : BeforeC c 0 u) :
    Wigner.Shell (m*c) where
  momentum := coords c (four m c u)
  on_shell := by
    have e := (mass_shell hm hc hu (charges m hu)).2
    rw [energy, momentum] at e
    rw [interval]
    apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
    linear_combination -e
  energy_pos := by
    rw [time_component hc]
    exact div_pos (mass_shell hm hc hu (charges m hu)).1 hc

theorem displacement {p q : Event} (h : BeforeC c p q) : BeforeC c 0 (q-p) := by
  rwa [BeforeC, sub_zero]

/-- Invariance of the action and covariance of the four-momentum follow
from the same length calculation. -/
theorem covariant (m : ℝ) {u v : Event} {M : Wigner.timeKeeping}
    (diff : coords c v = Wigner.toMatrix M *ᵥ coords c u) :
    action m c v = action m c u ∧
    coords c (four m c v) = Wigner.toMatrix M *ᵥ coords c (four m c u) := by
  have len : FreeAction.length c v = FreeAction.length c u := by
    have k := (Wigner.isFrame_toMatrix M).interval_mulVec (coords c u)
    rw [← diff, interval, interval] at k
    unfold FreeAction.length
    congr 1
    linarith
  refine ⟨by rw [action, action, len], ?_⟩
  unfold four
  rw [len]
  unfold coords at diff ⊢
  rw [map_smul, map_smul, map_smul, map_smul, mulVec_smul, diff]

/-- Every endpoint derivative measured in any inertial frame is on
the same future mass shell. Both the displacement and its charge transform
by the very same matrix, independently of the origin and the segment. -/
theorem energy_momentum_in_every_frame (h : Signals c G send) (r : Rods G)
    (hm : 0 < m) {g : Equiv.Perm Event} (hg : g ∈ G) :
    ∃ M : Wigner.timeKeeping, ∀ p q : Event, BeforeC c p q →
      let u := q-p
      let v := g q-g p
      coords c v = Wigner.toMatrix M *ᵥ coords c u ∧
      action m c v = action m c u ∧
      coords c (four m c v) = Wigner.toMatrix M *ᵥ coords c (four m c u) ∧
      Charges m c v (momentum m c v) (energy m c v) ∧
      ∀ P H, Charges m c v P H → 0 < H ∧ H^2 = ‖P‖^2*c^2 + m^2*c^4 := by
  obtain ⟨M,aff⟩ := poincare_3d (relativity (by simp) h r) hg
  refine ⟨M,fun p q pq => ?_⟩
  have dv := displacement (h.influence g hg p q pq)
  have diff : coords c (g q-g p) = Wigner.toMatrix M *ᵥ coords c (q-p) := by
    simp only [coords, map_sub, mulVec_sub]
    rw [aff q, aff p, add_sub_add_left_eq_sub]
  obtain ⟨ha,hf⟩ := covariant m diff
  exact ⟨diff, ha, hf, charges m dv, fun _ _ hp => mass_shell hm h.speed dv hp⟩

/-- The full Poincaré group realizes both signal experiments and the
rod comparison at every positive speed c. -/
theorem model (hc : 0 < c) :
    Signals c (poincareGroup hc.ne') (Trip (· < c)) ∧
    Signals c (poincareGroup hc.ne') (Flash c) ∧ Rods (poincareGroup hc.ne') :=
  protocols_and_rods (by simp) (relativity_poincareGroup hc)

/-- Every allowed momentum occurs as the endpoint derivative on the
worldline of a particle at rest, seen in a suitable frame. -/
theorem from_rest (hm : 0 < m) (hc : 0 < c) (w : Wigner.Shell (m*c)) :
    ∃ g ∈ poincareGroup hc.ne',
      let v := g (0,1) - g 0
      BeforeC c 0 v ∧ Charges m c v (momentum m c v) (energy m c v) ∧
      coords c (four m c v) = w.momentum := by
  have hmc := mul_pos hm hc
  let B := Wigner.boostFrame hmc w
  let g := poincareMap hc.ne' B 0
  have hg : g ∈ poincareGroup hc.ne' := ⟨B, 0, rfl⟩
  have hu : BeforeC c 0 ((0 : Space),1) := by simpa [BeforeC] using hc
  have hv := displacement ((relativity_poincareGroup hc).influence g hg _ _ hu)
  refine ⟨g,hg,hv,charges m hv,?_⟩
  have rest : coords c (four m c ((0 : Space),1)) = (Wigner.rest hmc).momentum := by
    ext i
    fin_cases i <;> simp [coords, four, FreeAction.length, stretch_apply, toCoords,
      Wigner.rest, Real.sqrt_sq hc.le, mul_div_cancel_right₀ _ hc.ne', mul_comm c m]
  have tr : coords c (g (0,1) - g 0) = Wigner.toMatrix B *ᵥ coords c (0,1) := by
    unfold g coords
    rw [poincareMap_apply, poincareMap_apply, add_sub_add_right_eq_sub, map_zero,
      sub_zero, lorentzPart_apply, stretch_inv hc.ne', toCoords_ofCoords]
  have k := congrArg Wigner.Shell.momentum (Wigner.boostFrame_rest hmc w)
  rw [Wigner.smul_momentum, ← rest] at k
  exact (covariant m tr).2.trans k

/-- The charges cover exactly Wigner's positive shell. -/
theorem onto (hm : 0 < m) (hc : 0 < c) (w : Wigner.Shell (m*c)) :
    ∃ (u : Event) (hu : BeforeC c 0 u), onShell hm hc hu = w := by
  obtain ⟨g,_,hu,_,hw⟩ := from_rest hm hc w
  exact ⟨_,hu,Wigner.Shell.ext hw⟩

end
end FromAxioms.ParticleFrames
