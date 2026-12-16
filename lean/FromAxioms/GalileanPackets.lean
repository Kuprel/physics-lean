import FromAxioms.GalileanSpin
import FromAxioms.QuantumField

/-!
# Wave packets on a common momentum space

The square root of the shell energy identifies the invariant measure
with flat momentum measure. For a boost and a spacetime translation we
divide out the rest oscillation and extend the resulting action to
inverse light speed zero. The rotation acts on an arbitrary continuous
spin space for the ordinary little group.
-/

namespace FromAxioms.GalileanPackets

open Wigner Matrix GalileanKinematics GalileanSpin MeasureTheory Filter Topology
open QuantumField (phase phase_add norm_phase)
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {m c : ℝ} (hm : 0 < m) (D : Rot →* Module.End ℂ V)

/-- Undo the density of the invariant shell measure. -/
def liftPacket (M : ℝ) (f : Momentum → V) (k : Shell M) : V :=
  (Real.sqrt (k.momentum 0) : ℂ) • f (spatial k.momentum)

theorem flat_density (f : Momentum → V) (p : Momentum) :
    (energyOf m p)⁻¹ * ‖liftPacket m f (shellPoint hm p)‖ ^ 2 = ‖f p‖ ^ 2 := by
  rw [liftPacket, spatial_shellPoint, norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (shellPoint hm p).energy_pos.le]
  exact inv_mul_cancel_left₀ (energyOf_pos hm p).ne' _

/-- The original induced action in flat momentum coordinates.
Space translations use +p·a, time translations use −Et and ℏ = 1. -/
def relativistic (hc : 0 < c) (u a : Momentum) (t : ℝ) (f : Momentum → V)
    (p : Momentum) : V :=
  let M := mul_pos hm hc
  let k := shellPoint M p
  phase (p ⬝ᵥ a - c * k.momentum 0 * t) •
    ((Real.sqrt (k.momentum 0) : ℂ)⁻¹ •
      massiveParticle M (D.comp (littleGroupEquiv M).toMonoidHom)
        (frame c⁻¹ u) (liftPacket (m*c) f) k)

/-- Remove the rest phase exp(−i mc²t). -/
def stripped (hc : 0 < c) (u a : Momentum) (t : ℝ) (f : Momentum → V) (p : Momentum) :=
  phase (m * c^2 * t) • relativistic hm D hc u a t f p

def amplitude (m q : ℝ) (u p : Momentum) : ℂ :=
  (Real.sqrt (scaled m q p) : ℂ)⁻¹ * Real.sqrt (scaled m q (pull m q u p))

def action (u a : Momentum) (t : ℝ) (f : Momentum → V) (q : ℝ) (p : Momentum) : V :=
  phase (p ⬝ᵥ a - kinetic m q p * t) •
    (amplitude m q u p • D (turn hm q u p) (f (pull m q u p)))

def galilean (m : ℝ) (u a : Momentum) (t : ℝ) (f : Momentum → V) (p : Momentum) : V :=
  phase (p ⬝ᵥ a - (p ⬝ᵥ p) / (2*m) * t) • f (p - m • u)

include hm in
private theorem ratio (hc : 0 < c) (u p : Momentum) :
    (Real.sqrt (energyOf (m*c) p) : ℂ)⁻¹ *
      Real.sqrt (energyOf (m*c) (pull m c⁻¹ u p)) = amplitude m c⁻¹ u p := by
  rw [energy_scaled hm hc, energy_scaled hm hc, Real.sqrt_mul hc.le, Real.sqrt_mul hc.le,
    Complex.ofReal_mul, Complex.ofReal_mul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ (by exact_mod_cast (Real.sqrt_pos.mpr hc).ne')]
  rfl

theorem exact_action (hc : 0 < c) (u a : Momentum) (t : ℝ) (f : Momentum → V) :
    stripped hm D hc u a t f = action hm D u a t f c⁻¹ := by
  funext p
  let k := shellPoint (mul_pos hm hc) p
  let Λ := frame c⁻¹ u
  change phase (m*c^2*t) • phase (p ⬝ᵥ a - c * energyOf (m*c) p * t) •
    (Real.sqrt (energyOf (m*c) p) : ℂ)⁻¹ •
      D (wignerRotation (mul_pos hm hc) Λ (Λ⁻¹ • k)) (liftPacket (m*c) f (Λ⁻¹ • k)) = _
  have e : m*c^2*t + (p ⬝ᵥ a - c * energyOf (m*c) p * t) = p ⬝ᵥ a - kinetic m c⁻¹ p * t := by
    rw [← kinetic_exact hm hc]
    ring
  unfold Λ k
  rw [smul_smul, ← phase_add, e, turn_exact hm hc, inverse_point hm hc, liftPacket,
    spatial_shellPoint, map_smul, action]
  congr 1
  rw [smul_smul, show (shellPoint (mul_pos hm hc) (pull m c⁻¹ u p)).momentum 0 =
    energyOf (m*c) (pull m c⁻¹ u p) from rfl, ratio hm hc]

theorem at_zero (u a : Momentum) (t : ℝ) (f : Momentum → V) :
    action hm D u a t f 0 = galilean m u a t f := by
  have hs : (Real.sqrt m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hm).ne'
  funext p
  simp [action, galilean, kinetic, amplitude, turn_zero, pull_zero hm, scaled_zero hm,
    hs, two_mul]

/-- Unitarity of the spin action implies conservation of the usual
momentum probability after the change of density. -/
theorem probability (hD : ∀ r v, ‖D r v‖ = ‖v‖) (hc : 0 < c)
    (u a : Momentum) (t : ℝ) (f : Momentum → V) :
    ∫ p, ‖stripped hm D hc u a t f p‖^2 = ∫ p, ‖f p‖^2 := by
  have h := massiveParticle_total_probability (mul_pos hm hc)
    (D.comp (littleGroupEquiv (mul_pos hm hc)).toMonoidHom) (fun r v => hD _ v)
    (frame c⁻¹ u) (liftPacket (m*c) f)
  simp_rw [flat_density] at h
  rw [← h]
  congr 1
  funext p
  simp only [stripped, relativistic, norm_smul, norm_phase, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (shellPoint (mul_pos hm hc) p).energy_pos.le]
  rfl

def ContinuousSpin : Prop := Continuous fun z : Rot × V => D z.1 z.2

theorem continuous_action (hD : ContinuousSpin D) (u a : Momentum) (t : ℝ)
    {f : Momentum → V} (hf : Continuous f) :
    Continuous (Function.uncurry (action hm D u a t f)) := by
  let r := fun z : ℝ × Momentum => z.1
  let p := fun z : ℝ × Momentum => z.2
  have hr : Continuous r := continuous_fst
  have hp : Continuous p := continuous_snd
  have hpu := continuous_pull m u hr hp
  have h₁ := (show Continuous fun z : Rot × V => D z.1 z.2 from hD).comp
    ((continuous_turn hm u hr hp).prodMk (hf.comp hpu))
  have h₂ : Continuous fun z => amplitude m (r z) u (p z) := by
    unfold amplitude
    exact ((Complex.continuous_ofReal.comp (continuous_scaled m hr hp).sqrt).inv₀ (fun z => by
      simp only [Function.comp_apply]
      exact_mod_cast (Real.sqrt_pos.mpr (scaled_pos hm (r z) (p z))).ne')).mul
        (Complex.continuous_ofReal.comp (continuous_scaled m hr hpu).sqrt)
  have hd : Continuous fun z => p z ⬝ᵥ a := by unfold dotProduct; fun_prop
  have h₃ := hd.sub ((continuous_kinetic hm hr hp).mul (continuous_const (y := t)))
  exact ((Complex.continuous_ofReal.comp h₃).mul (continuous_const (y := Complex.I))).cexp.smul (h₂.smul h₁)

theorem support_in (u a : Momentum) (t : ℝ) {f : Momentum → V}
    (hf : HasCompactSupport f) {s : Set ℝ} (hs : IsCompact s) :
    ∃ K : Set Momentum, IsCompact K ∧
      ∀ q ∈ s, ∀ p ∉ K, action hm D u a t f q p = 0 := by
  let back := fun z : ℝ × Momentum => pull m z.1 (-u) z.2
  have hb : Continuous back := continuous_pull _ _ continuous_fst continuous_snd
  refine ⟨_, (hs.prod (show IsCompact (tsupport f) from hf)).image hb, ?_⟩
  intro q hq p hp
  have h : f (pull m q u p) = 0 := by
    by_contra ne
    exact hp ⟨(q,pull m q u p), ⟨hq,subset_tsupport f ne⟩, undo hm q u p⟩
  simp [action,h]

theorem action_mem (hD : ContinuousSpin D) (u a : Momentum) (t : ℝ)
    {f : Momentum → V} (hf : Continuous f) (hk : HasCompactSupport f) (q : ℝ) :
    MemLp (action hm D u a t f q) 2 volume := by
  obtain ⟨K,hK,h⟩ := support_in hm D u a t hk (isCompact_singleton (x := q))
  have hcont : Continuous (action hm D u a t f q) :=
    (continuous_action hm D hD u a t hf).comp (continuous_const.prodMk continuous_id)
  exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
    (fun p hp => by_contra fun e => hp (h q rfl p e)))

end
end FromAxioms.GalileanPackets
