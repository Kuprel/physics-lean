import math.TensorPackets

/-!
# A free spin-two Hamiltonian with uniform low-energy dispersion
-/
namespace Theory.TensorWaves
noncomputable section
open DispersiveWave SymmetricPackets MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

open SchrodingerMath

variable {s h : ℝ} (r : Regulator)

/-- A basis-independent sum over the modes in an n-particle packet. -/
def sumFrequency (s : ℝ) (r : Regulator) {n} (x : Fin n → Label) : ℝ :=
  ∑ i, frequency s r ‖(x i).1‖

theorem sector_sum (s h : ℝ) {n} (x : Fin n → Label) :
    ∑ i, quantum s h r (x i) = h * sumFrequency s r x := by
  simp only [quantum,sumFrequency,Finset.mul_sum]

theorem energy_formula (u : (H s h r).domain) (n : ℕ) :
    ∀ᵐ x ∂sector (modes s r) n, (H s h r u) (pack n x) =
      ((h * sumFrequency s r x : ℝ) : ℂ) * u.val (pack n x) := by
  simpa only [H,sector_sum] using! sector_energy (modes s r) (measured r s h) u n

theorem full_domain (u : States s r) :
    u ∈ (H s h r).domain ↔
      (∑' n : ℕ, ∫⁻ x, ‖((h * sumFrequency s r x : ℝ) : ℂ) * u (pack n x)‖ₑ ^ 2
        ∂sector (modes s r) n) < ∞ := by
  simpa only [H,sector_sum] using! SymmetricPackets.domain (modes s r) (measured r s h) u

theorem phase_formula (hh : 0 < h) (u : States s r) (n : ℕ) (t : ℝ) :
    ∀ᵐ x ∂sector (modes s r) n, ((U s h r).U t u) (pack n x) =
      Multiplier.phase (sumFrequency s r x) t * u (pack n x) := by
  filter_upwards [sector_action (modes s r) (measured r s h) u n (t/h)] with x hx
  rw [show (U s h r).U t = (SymmetricPackets.motion (modes s r) (measured r s h)).U (t/h)
    from rfl,hx,sector_sum,Multiplier.phase,Multiplier.phase,← mul_assoc,div_mul_cancel₀ _ hh.ne']

/-- h and s vary over positive reals. Each regulator gives one
nonnegative self-adjoint energy and its strongly continuous unitary group.
The n-particle phase uses exactly the frequencies of the real oscillators. -/
structure Dynamics (s h : ℝ) (r : Regulator) : Prop where
  adjoint : IsSelfAdjoint (H s h r)
  dense : Dense ((H s h r).domain : Set (States s r))
  nonnegative : ∀ u : (H s h r).domain, 0 ≤ (⟪u.val,H s h r u⟫_ℂ).re
  vacuum_unit : ‖vacuum (modes s r)‖ = 1
  vacuum_zero : (vacuum (modes s r),0) ∈ (H s h r).graph
  strong : ∀ u, Continuous (fun t => (U s h r).U t u)
  equation : ∀ u : (H s h r).domain, ∀ t, HasDerivAt (fun a => (U s h r).U a u.val)
    ((-Complex.I / (h:ℂ)) • (U s h r).U t (H s h r u)) t
  phase : ∀ u n t, ∀ᵐ x ∂sector (modes s r) n, ((U s h r).U t u) (pack n x) =
    Multiplier.phase (sumFrequency s r x) t * u (pack n x)

theorem dynamics (hs : 0 < s) (hh : 0 < h) : Dynamics s h r :=
  ⟨self_adjoint _ (measured r s h),domain_dense _ (measured r s h),
    SymmetricPackets.positive _ (measured r s h) (quantum_nonneg r hs hh),
    norm_vacuum _,vacuum_energy _ (measured r s h),(U s h r).strong,
    SymmetricPackets.schrodinger _ (measured r s h) h,phase_formula r hh⟩

/-- Both helicities occur at every momentum in the common low-energy
range, and the residual there has a single regulator-independent bound. -/
theorem planck_scale_graviton_dispersion {G h : ℝ} (hG : 0 < G) (hh : 0 < h) :
    let s := G*h
    (∀ r, Dynamics s h r) ∧
    (∀ r p, 0 < p → q s p ≤ 1/2 →
      keep s r p ∧ |frequency s r p ^ 2 / p^2 - 1 - 1*q s p| ≤ 1*q s p^2) ∧
    ∀ r k, k ≠ 0 → q s ‖k‖ ≤ 1/2 → ∀ σ d, 0 < d →
      ∃ u : (H s h r).domain, 0 < ‖u.val‖ ∧
        (∀ᵐ z ∂space (modes s r), u.val z ≠ 0 → z ∈ single (window k σ d)) ∧
        ‖H s h r u - ((h * frequency s r ‖k‖ : ℝ) : ℂ) • u.val‖ ≤ d * ‖u.val‖ := by
  intro s
  have hs : 0 < s := mul_pos hG hh
  exact ⟨fun r => dynamics r hs hh,fun r _ => low_energy r hs,
    fun r _ hk hl σ _ hd => resolve r hk hl σ h hd⟩

end
end Theory.TensorWaves
