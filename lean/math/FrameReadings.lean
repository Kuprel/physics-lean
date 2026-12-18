import math.RecordSignals
import math.PartialReadings

/-!
# Fixing the scale of record charts by a shared length comparison

A simultaneous pair supplies a spatial distance to a binary detector.
Only simultaneous pairs in the actual charts are calibrated. A nonzero
transverse pair determines the dilation of one chart change. Its squared
interval law then extends to the generated group, even for compositions
whose intermediate readings are not simultaneous.
-/
namespace Theory
noncomputable section
open RecordSignals Causality CausalCone CausalFrames SignalAccess
  RodCalibration Module Set
open scoped InnerProductSpace

variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FrameReadings

def simultaneous (D : Experiment F X E) (i : F) (z : X × X) :=
  (D.chart i z.2 - D.chart i z.1).2 = 0

def lengthValue (D : Experiment F X E) (i : F) (z : X × X) :=
  ‖(D.chart i z.2 - D.chart i z.1).1‖

def rodProbe (D : Experiment F X E) :=
  PartialReadings.read (simultaneous D) (lengthValue D)

/-- In a fixed chart a readout of spatial length can use any scale. -/
def rodReadout (D : Experiment F X E) (meter : ℝ → ℝ) (i : F) (z : X × X) (_ : Unit) :=
  meter (lengthValue D i z)

variable {D : Experiment F X E}
  {r : F → X × X → Unit → ℝ}

variable (dim : 2 ≤ finrank ℝ E)

include dim in
/-- For a single chart change choose a pair simultaneous in both systems.
The scale is fixed before using any inverse or composition of rod tests. -/
theorem single {c : ℝ} {G : Subgroup (Equiv.Perm (E × ℝ))}
    (order : Causal c G) {g : Equiv.Perm (E × ℝ)} (hg : g ∈ G)
    (agree : ∀ p q, (q-p).2 = 0 → (g q-g p).2 = 0 → ‖(g q-g p).1‖ = ‖(q-p).1‖)
    (p q : E × ℝ) :
    minkC c (g q-g p) (g q-g p) = minkC c (q-p) (q-p) := by
  have hc := order.speed.ne'
  have auto := causalAuto_rescale (g := g) hc (order.influence g hg)
    (order.influence g⁻¹ (G.inv_mem hg))
  obtain ⟨lam,hl,L,hL,ht,aff⟩ := CausalLorentz.zeeman dim auto
  obtain ⟨x,hx,zero⟩ := transverse dim L
  have scaled : stretch c (g (x,0) - g 0) = Real.sqrt lam • L (x,0) := by
    have e := aff (x,0)
    rw [rescale_apply,rescale_apply,map_zero,stretch_apply c⁻¹,mul_zero] at e
    rw [map_sub,e,add_sub_cancel_left]
  have sim : (g (x,0) - g 0).2 = 0 := by
    have e := congrArg Prod.snd scaled
    rw [stretch_apply,Prod.smul_snd,zero,smul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hc
  have len : ‖(g (x,0) - g 0).1‖ = ‖x‖ := by
    simpa using agree 0 (x,0) (by simp) sim
  have nl : ‖(L (x,0)).1‖ = ‖x‖ := by
    have eq := hL (x,0) (x,0)
    rw [mink_self,mink_self,zero] at eq
    simpa using eq
  have vec : (g (x,0) - g 0).1 = Real.sqrt lam • (L (x,0)).1 := congrArg Prod.fst scaled
  rw [vec,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),nl] at len
  have unit := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (len.trans (one_mul _).symm)
  simp only [unit,one_smul] at aff
  obtain ⟨A,iso,_,formula⟩ := poincare_of_rescale hc hL ht aff
  rw [formula q,formula p,add_sub_add_left_eq_sub,← map_sub,iso]

include dim

/-- Alignment is tested at the origin, two axis events and the transverse
plane. It does not prescribe linearity or any time readings. -/
def Aligned (e : E) (g : Equiv.Perm (E × ℝ)) : Prop :=
  g 0 = 0 ∧ (∃ a : ℝ, 0 < a ∧ (g (e,0)).1 = a • e) ∧
    (∃ b : ℝ, (g (0,1)).1 = b • e) ∧
    ∀ y : E, ⟪e,y⟫_ℝ = 0 → g (y,0) = (y,0)
end FrameReadings
end
end Theory
