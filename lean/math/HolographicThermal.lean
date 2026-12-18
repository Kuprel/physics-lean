import math.HolographicEncoding
import math.HolographicBalance
import math.HolographicStability
import math.BoundaryProbe
import math.Thermofield

/-!
# Thermal tests for finite boundary encodings

The entropy defect at one Gibbs state controls all reference systems.
With nondegenerate energies, one coherent comparison suffices per side
of a bipartite code. The two comparisons share the same product Gibbs
reference. Each tests an entire algebra, including coherences with the
other logical factor.

These statements concern arbitrary finite isometries. No gravitational
field equation or identification of the code with a spacetime is needed.
-/

namespace Theory.HolographicCode
noncomputable section
open Matrix Composite ComplementRecovery Universal RelativeEntropy KMSFinite
  Shannon TraceDistance
open scoped ComplexOrder Kronecker

variable {K A B R : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
  {E : K → ℝ} {β : ℝ} {v : K → ℂ} {U : Matrix (A × B) K ℂ}

/-- A complete characterization for testing with a pure state and a
Gibbs reference. Equal energy levels obstruct a universal pure probe. -/
theorem thermal_test_iff (hb : 0 < β) (hn : star v ⬝ᵥ v = 1) :
    TestsRecovery (ketbra v v) (gibbs E β) ↔ Function.Injective E ∧ ∀ i, v i ≠ 0 := by
  have h : Function.Injective (Thermal.gibbs E 1 β⁻¹) ↔ Function.Injective E := by
    constructor
    · intro he i j eq
      apply he
      simp only [Thermal.gibbs,eq]
    intro he i j eq
    exact Thermal.weights_injective he one_pos (inv_pos.mpr hb) (congrArg Complex.ofReal eq)
  rw [← h]
  exact diagonal_test (w := Thermal.gibbs E 1 β⁻¹) (Thermal.density_state _ _ _).1
    (Thermal.density_support _ _ _ PosSemidef.one) hn

theorem coherent_test (hv : Uᴴ * U = 1) (he : Function.Injective E) (hb : 0 < β) :
    relativeEntropy (kept U (probe K none)) (kept U (gibbs E β)) =
      relativeEntropy (probe K none) (gibbs E β) ↔ Reconstructs U := by
  have n : star (fun _ : K => amp K) ⬝ᵥ (fun _ : K => amp K) = 1 :=
    (ketbra_trace _ _).symm.trans (probe_trace none)
  have h := (thermal_test_iff (E := E) hb n).mpr ⟨he,fun _ => amp_ne_zero⟩
  exact test_all (Thermal.density_state _ _ _).1 (Thermal.density_support _ _ _ PosSemidef.one)
    n h hv

/-- Repeated energy levels are harmless for the entropy-defect test.
It uses the complementary output as well as the retained output. -/
theorem thermal_entropy (hv : Uᴴ * U = 1) (E : K → ℝ) (β : ℝ) :
    Reconstructs U ↔ vonNeumann 1 (kept U (gibbs E β)) =
      vonNeumann 1 (gibbs E β) + vonNeumann 1 (lost U (gibbs E β)) := by
  have g := Thermal.density_state E 1 β⁻¹
  rw [faithful_criterion hv g.1 g.2 (Thermal.minWeight_pos E 1 β⁻¹)
    (Thermal.density_floor E 1 β⁻¹),defect,sub_eq_zero,eq_comm]
  rfl

/-- A thermal test also bounds leakage for mixed entangled inputs. The
minimum eigenvalue is the actual smallest Gibbs probability. -/
theorem thermal_leakage (hv : Uᴴ * U = 1) (E : K → ℝ) (β : ℝ)
    {ω : Matrix (K × R) (K × R) ℂ} (hp : ω.PosSemidef) (ht : ω.trace = 1) :
    2 * (distance (leak_pos U hp ht)
      ((ptraceA_posSemidef hp).kronecker (lost_pos U (Thermal.density_state E 1 β⁻¹).1)))^2 ≤
        defect U (gibbs E β) / Thermal.minWeight E 1 β⁻¹ :=
  leakage_distance hv (Thermal.density_state E 1 β⁻¹).1 (Thermal.density_state E 1 β⁻¹).2
    (Thermal.minWeight_pos E 1 β⁻¹) (Thermal.density_floor E 1 β⁻¹) hp ht

section Sides
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y] {V : Matrix (A × B) (X × Y) ℂ}
  {L : X → ℝ} {H : Y → ℝ}

omit [DecidableEq K] in
private theorem coeff (E : K → ℝ) (β : ℝ) (i : K) :
    (Thermofield.amplitude E β i : ℂ) * star (Thermofield.amplitude E β i : ℂ) =
      (Thermal.gibbs E 1 β⁻¹ i : ℂ) := by
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Thermofield.amplitude_sq]

/-- The spectator is thermal. Changing only the tested factor to the
coherent superposition tests every operator of that factor. -/
theorem regional_test (hv : Vᴴ * V = 1) (L : X → ℝ) (he : Function.Injective H) (hb : 0 < β) :
    relativeEntropy (kept V (gibbs L β ⊗ₖ probe Y none)) (kept V (gibbs L β ⊗ₖ gibbs H β)) =
      relativeEntropy (probe Y none) (gibbs H β) ↔ Represents V := by
  let c := fun i => (Thermofield.amplitude L β i : ℂ)
  have hc : (∑ i, c i * star (c i)) = 1 := by
    simp only [c,coeff,← Complex.ofReal_sum,Thermal.gibbs_sum,Complex.ofReal_one]
  have hn : ∀ i, c i ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.mpr (Thermofield.amplitude_pos L β i).ne'
  have t := coherent_test (attach_iso hv hc) he hb
  rw [attach_iff hn,attach_output,attach_output] at t
  simp only [c,coeff] at t
  exact t

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    [Nonempty X] [Nonempty Y] [Fintype A] in
private theorem backwards (V : Matrix (A × B) (X × Y) ℂ) (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ) :
    kept (exchange V) (Q ⊗ₖ P) = lost V (P ⊗ₖ Q) := by
  have t : exchange (Q ⊗ₖ P) = P ⊗ₖ Q := by ext; simp [exchange,mul_comm]
  rw [← exchange_lost,exchange_twice,t]

/-- The two tests share one reference. Together they determine recovery
on both sides, including the entropy formulas for all correlated inputs. -/
theorem two_tests (hv : Vᴴ * V = 1) (hl : Function.Injective L)
    (he : Function.Injective H) (hb : 0 < β) :
    let Γ := gibbs L β ⊗ₖ gibbs H β
    Complementary V ↔
      relativeEntropy (lost V (probe X none ⊗ₖ gibbs H β)) (lost V Γ) =
        relativeEntropy (probe X none) (gibbs L β) ∧
      relativeEntropy (kept V (gibbs L β ⊗ₖ probe Y none)) (kept V Γ) =
        relativeEntropy (probe Y none) (gibbs H β) := by
  intro Γ
  have h := regional_test (exchange_iso hv) H hl hb
  rw [backwards,backwards] at h
  dsimp only [Γ]
  rw [h,regional_test hv L he hb]
  exact ⟨fun s => ⟨s.left,s.right⟩,fun s => ⟨hv,s.1,s.2⟩⟩


variable {ρ σ : Matrix (X × Y) (X × Y) ℂ}

/-- The entropy deficit on the retained region agrees exactly with
the logical free-energy deficit in units kT. The reference only needs
the correct marginal, so it can itself be entangled. -/
theorem Complementary.thermal_gap (h : Complementary V) (hp : ρ.PosSemidef) (tp : ρ.trace = 1)
    (hs : σ.PosSemidef) (ref : ptraceA σ = gibbs H β) :
    relativeEntropy (kept V ρ) (kept V σ) =
      ↑(β * Thermal.meanEnergy H (fun i => (ptraceA ρ i i).re) +
        Real.log (Thermal.partition H 1 β⁻¹) + areaTerm V - vonNeumann 1 (kept V ρ)) := by
  rw [h.relative hp hs,ref,gibbs,Thermal.gibbs_divergence H _ _ (ptraceA_posSemidef hp)
    ((ptraceA_trace ρ).trans tp),h.formula hp tp,EReal.coe_eq_coe_iff,one_mul,div_inv_eq_mul]
  ring

/-- The sharp thermal entropy bound. Equality is exactly the KMS
condition on the retained logical subsystem, even for degenerate levels. -/
theorem Complementary.thermal_bound (h : Complementary V) (H : Y → ℝ)
    (hb : 0 < β) (hp : ρ.PosSemidef) (tp : ρ.trace = 1) :
    let upper := β * Thermal.meanEnergy H (fun i => (ptraceA ρ i i).re) +
      Real.log (Thermal.partition H 1 β⁻¹) + areaTerm V
    vonNeumann 1 (kept V ρ) ≤ upper ∧
    (vonNeumann 1 (kept V ρ) = upper ↔ KMS H β (ptraceA ρ)) := by
  intro upper
  have p := ptraceA_posSemidef hp
  have t := (ptraceA_trace ρ).trans tp
  have g : (gibbs H β).PosSemidef ∧ (gibbs H β).trace = 1 := Thermal.density_state H 1 β⁻¹
  have r : ptraceA (flat X ⊗ₖ gibbs H β) = gibbs H β := by
    rw [ptraceA_kronecker,flat_trace,one_smul]
  have eq := h.thermal_gap hp tp ((flat_pos X).kronecker g.1) r
  rw [h.relative hp ((flat_pos X).kronecker g.1),r] at eq
  have pos := RelativeEntropy.nonneg p g.1 t g.2
  have zero := RelativeEntropy.eq_zero_iff p g.1 t g.2
  change 0 ≤ relativeEntropy (ptraceA ρ) (gibbs H β) at pos
  change relativeEntropy (ptraceA ρ) (gibbs H β) = 0 ↔ ptraceA ρ = gibbs H β at zero
  rw [eq,← EReal.coe_zero,EReal.coe_le_coe_iff,sub_nonneg] at pos
  rw [eq,← EReal.coe_zero,EReal.coe_eq_coe_iff,sub_eq_zero] at zero
  exact ⟨pos,eq_comm.trans (zero.trans (iff_gibbs H β (ptraceA ρ) hb t).symm)⟩

/-- A concrete complementary code with a thermal pair inserted across
the cut. The offset is computed from its finite partition function. -/
theorem thermal_code (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (E : K → ℝ) (β : ℝ) :
    let V := insert X Y (Thermofield.pair E β)
    Complementary V ∧ areaTerm V =
      β * Thermal.meanEnergy E (Thermal.gibbs E 1 β⁻¹) + Real.log (Thermal.partition E 1 β⁻¹) := by
  intro V
  obtain ⟨h,e⟩ := insert_code X Y (Thermofield.pair E β) (Thermofield.norm E β)
  rw [Thermofield.left] at e
  have g := Thermal.density_state E 1 β⁻¹
  have eq := Thermal.gibbs_divergence E 1 β⁻¹ g.1 g.2
  rw [RelativeEntropy.self,← EReal.coe_zero,EReal.coe_eq_coe_iff,one_mul,div_inv_eq_mul] at eq
  have m : Thermal.meanEnergy E (fun i => (Thermal.density E 1 β⁻¹ i i).re) =
      Thermal.meanEnergy E (Thermal.gibbs E 1 β⁻¹) := by simp [Thermal.density]
  rw [m,mul_comm] at eq
  exact ⟨h,e.trans (sub_eq_zero.mp eq.symm).symm⟩

end Sides
end
end Theory.HolographicCode
