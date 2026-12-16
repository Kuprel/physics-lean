import FromAxioms.NullSlabFlux
import FromAxioms.LightSheets

/-!
# Entropy balance between a spacelike slice and a null sheet

Use coordinates 0 ≤ t ≤ x ≤ L on each generator's part of the spacetime
region. At t = 0 the initial slice has density u. On t = x the outward
flux is u - v, and at x = L it is v. The transverse divergence is signed.
All three components include the appropriate volume weight. A nonnegative
local divergence permits entropy production in the interior.
-/

namespace FromAxioms.Spacelike
noncomputable section
open MeasureTheory Set NullSlabFlux LightSheets

/-- The longitudinal components are specified per unit transverse area.
The transverse term is already a divergence density in these coordinates. -/
structure Current where
  area : Profile
  density : Profile
  flow : Profile
  dt : Profile
  dx : Profile
  side : Profile

namespace Current

def u (j : Current) : Profile := j.area * j.density
def v (j : Current) : Profile := j.area * j.flow
def production (j : Current) : Profile := j.dt + j.dx + j.side

/-- Entropy on a subset of the initial spacelike slice. -/
def onSlice (j : Current) (r : Set ℝ) : ℝ := ∫ x in r, j.u (0,x)

/-- Match the area and normal flux pointwise, including the first cut.
Only the local second law and derivatives enter the balance calculation. -/
structure Along (j : Current) (B : Beam) (L : ℝ) : Prop where
  length : 0 ≤ L
  time_cont : Continuous j.u
  space_cont : Continuous j.v
  dt_cont : Continuous j.dt
  dx_cont : Continuous j.dx
  side_cont : Continuous j.side
  time_deriv : ∀ t x, HasDerivAt (fun r => j.u (r,x)) (j.dt (t,x)) t
  space_deriv : ∀ t x, HasDerivAt (fun r => j.v (t,r)) (j.dx (t,x)) x
  future : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, 0 ≤ j.v (t,x) ∧ j.v (t,x) ≤ j.u (t,x)
  second : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, 0 ≤ j.production (t,x)
  jacobian : ∀ x ∈ Icc 0 L, j.area (x,x) = B.area x
  normal : ∀ x ∈ Icc 0 L, j.density (x,x) - j.flow (x,x) = B.s x

variable {j : Current} {B : Beam} {L : ℝ}

theorem Along.area (h : j.Along B L) : j.area (0,0) = B.area 0 :=
  h.jacobian 0 (left_mem_Icc.mpr h.length)

theorem Along.sheet_flux (h : j.Along B L) : cut (j.u - j.v) L = B.entropy L := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.length]
  intro x hx
  change j.area (x,x) * j.density (x,x) - j.area (x,x) * j.flow (x,x) = _
  rw [← mul_sub, h.normal x hx, h.jacobian x hx, mul_comm]

theorem Along.balance (h : j.Along B L) :
    initial j.u L + through j.production L =
      B.entropy L + face j.v L + through j.side L := by
  have hp : Continuous j.production := (h.dt_cont.add h.dx_cont).add h.side_cont
  have he := NullSlabFlux.balance (side := j.side - j.production) h.length h.time_cont
    h.space_cont h.dt_cont h.dx_cont h.time_deriv h.space_deriv (fun z => by
      simp only [production, Pi.add_apply, Pi.sub_apply]
      ring)
  rw [h.sheet_flux, through_sub L h.side_cont hp] at he
  linarith

theorem Along.produced_nonneg (h : j.Along B L) : 0 ≤ through j.production L :=
  intervalIntegral.integral_nonneg h.length fun x hx =>
    intervalIntegral.integral_nonneg hx.1 (h.second x hx)

theorem Along.slice_le (h : j.Along B L) {r : Set ℝ} (hr : r ⊆ Icc 0 L) :
    j.onSlice r ≤ initial j.u L := by
  rw [initial, intervalIntegral.integral_of_le h.length, ← integral_Icc_eq_integral_Ioc]
  have hf : Continuous (fun x => j.u (0,x)) :=
    h.time_cont.comp (continuous_const.prodMk continuous_id)
  refine setIntegral_mono_set (hf.continuousOn.integrableOn_compact isCompact_Icc) ?_
    (ae_of_all _ fun _ hx => hr hx)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have ht := h.future x hx 0 (left_mem_Icc.mpr hx.1)
  exact ht.1.trans ht.2

theorem Along.end_closed (h : j.Along B L) (he : ∀ t ∈ Icc 0 L, j.v (t,L) = 0) :
    face j.v L = 0 := by
  unfold face
  have heq : EqOn (fun t => j.v (t,L)) (fun _ => 0) (uIcc 0 L) := by
    rw [uIcc_of_le h.length]
    exact fun t ht => he t ht
  rw [intervalIntegral.integral_congr heq]
  simp

theorem Along.side_nonpos (h : j.Along B L)
    (hs : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 x, j.side (t,x) ≤ 0) :
    through j.side L ≤ 0 := by
  have hn : 0 ≤ through (-j.side) L :=
    intervalIntegral.integral_nonneg h.length fun x hx =>
      intervalIntegral.integral_nonneg hx.1 fun t ht => neg_nonneg.mpr (hs x hx t ht)
  simpa [through, intervalIntegral.integral_neg] using hn

end Current
end
end FromAxioms.Spacelike
