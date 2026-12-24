import math.SlabReadings
import math.EntropySignals

/-!
# From finite balances to the stress continuity equations

Integrate in time at fixed longitudinal coordinate. Each balance
involves an initial reading and the accumulated spatial and side fluxes.
The fundamental theorem of calculus recovers both time derivatives.
-/
noncomputable section
namespace Theory
open Real Set MeasureTheory NullSlabFlux Spacelike LightSheets NullStress

namespace SlabReadings

def scale01 (x : ℝ) := (1 + exp x)⁻¹

theorem scale01_injective : Function.Injective scale01 := by
  intro x y h
  exact exp_injective (add_left_cancel (inv_injective h : 1 + exp x = 1 + exp y))

theorem scale01_mem (x : ℝ) : scale01 x ∈ Icc (0:ℝ) 1 :=
  ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (le_add_of_nonneg_right (exp_pos x).le)⟩

theorem matches_iff {x y : ℝ} : matchesRate x y ↔ x = y :=
  ⟨read,fun h => ⟨scale01,scale01_injective,scale01_mem,congrArg _ h⟩⟩

theorem compare_iff {j : Current} {B : Beam} {x : ℝ} :
    SealedReadings.compareAt j B x ↔
      j.area (x,x) = B.area x ∧ j.density (x,x) - j.flow (x,x) = B.s x := by
  constructor
  · rintro ⟨_,inj,_,a,b⟩
    exact ⟨inj a,inj b⟩
  · rintro ⟨a,b⟩
    exact ⟨scale01,scale01_injective,scale01_mem,congrArg _ a,congrArg _ b⟩

theorem streams_iff {u v : ℝ} :
    (∃ s a : ℝ, 0 ≤ s ∧ |a| ≤ 1 ∧ u = s ∧ v = a*s) ↔ |v| ≤ u := by
  constructor
  · rintro ⟨s,a,hs,ha,rfl,rfl⟩
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_of_le_one_left hs ha
  · intro h
    rcases ((abs_nonneg v).trans h).eq_or_lt with hu|hu
    · have hv : v = 0 := abs_nonpos_iff.mp (h.trans hu.ge)
      exact ⟨u,0,hu.le,by simp,rfl,by rw [zero_mul,hv]⟩
    exact ⟨u,v/u,hu.le,by rw [abs_div,abs_of_pos hu]; exact (div_le_one hu).mpr h,
      rfl,(div_mul_cancel₀ v hu.ne').symm⟩

def temporal (f : Profile) : Profile := fun z => deriv (fun t => f (t,z.2)) z.1
def spatial (f : Profile) : Profile := fun z => deriv (fun x => f (z.1,x)) z.2

def balanceRate (j s : Profile) : Profile := -(spatial j + s)

def stripBalance (q j s : Profile) : Prop :=
  ∀ t x, q (t,x) - q (0,x) = ∫ r in (0:ℝ)..t, balanceRate j s (r,x)

theorem strip_iff {q j s : Profile} (dj : Continuous (spatial j)) (side : Continuous s) :
    stripBalance q j s ↔ ∀ t x, HasDerivAt (fun r => q (r,x)) (balanceRate j s (t,x)) t := by
  have cont (x : ℝ) : Continuous (fun r => balanceRate j s (r,x)) :=
    (dj.add side).neg.comp (continuous_id.prodMk continuous_const)
  constructor
  · intro h t x
    have e : (fun r => q (r,x)) =
        fun u => (∫ r in (0:ℝ)..u, balanceRate j s (r,x)) + q (0,x) :=
      funext fun u => sub_eq_iff_eq_add.mp (h u x)
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right ((cont x).intervalIntegrable 0 t)
      ((cont x).stronglyMeasurableAtFilter _ _) (cont x).continuousAt).add_const _
  · intro h t x
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => q (r,x)) (fun r _ => h r x) ((cont x).intervalIntegrable 0 t)).symm

/-- Data for the two balances. There are no independent variables for the
time derivatives of the energy and momentum densities. -/
structure Integrated (T : Stress) (s u : Profile) : Prop where
  cont : Continuous T
  exchange : ∀ z, T z 1 0 = T z 0 1
  flux : ∀ t, Differentiable ℝ (fun x => current T (t,x))
  force : ∀ t, Differentiable ℝ (fun x => pressure T (t,x))
  currentSlope : Continuous (spatial (current T))
  pressureSlope : Continuous (spatial (pressure T))
  sideEnergy : Continuous s
  sideMomentum : Continuous u
  first : stripBalance (energy T) (current T) s
  second : stripBalance (current T) (pressure T) u

variable {T : Stress} {s u : Profile}

theorem Integrated.test (h : Integrated T s u) : StressTest T s u := by
  refine ⟨h.cont,fun z => matches_iff.mpr (h.exchange z),
    balanceRate (current T) s,spatial (current T),balanceRate (pressure T) u,spatial (pressure T),
    (h.currentSlope.add h.sideEnergy).neg,h.currentSlope,
    (h.pressureSlope.add h.sideMomentum).neg,h.pressureSlope,
    (strip_iff h.currentSlope h.sideEnergy).mp h.first,
    fun t x => (h.flux t x).hasDerivAt,
    (strip_iff h.pressureSlope h.sideMomentum).mp h.second,
    fun t x => (h.force t x).hasDerivAt,
    fun _ => matches_iff.mpr rfl,fun _ => matches_iff.mpr rfl⟩

theorem stress_iff : StressTest T s u ↔ Integrated T s u := by
  refine ⟨fun h => ?_,Integrated.test⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,dt,dx,dt',dx',e,p⟩ := h.transfers
  have be : b = spatial (current T) := funext fun z => (dx z.1 z.2).deriv.symm
  have de : d = spatial (pressure T) := funext fun z => (dx' z.1 z.2).deriv.symm
  subst b d
  have es : s = -a - spatial (current T) := by
    ext z
    simp only [Pi.sub_apply,Pi.neg_apply]
    linarith [read (e z)]
  have eu : u = -c - spatial (pressure T) := by
    ext z
    simp only [Pi.sub_apply,Pi.neg_apply]
    linarith [read (p z)]
  have hs : Continuous s := es.symm ▸ ha.neg.sub hb
  have hu : Continuous u := eu.symm ▸ hc.neg.sub hd
  refine ⟨h.cont,fun z => read (h.exchange z),
    fun t x => (dx t x).differentiableAt,fun t x => (dx' t x).differentiableAt,
    hb,hd,hs,hu,(strip_iff hb hs).mpr ?_,(strip_iff hd hu).mpr ?_⟩
  · intro t x
    exact (show a (t,x) = balanceRate (current T) s (t,x) from read (e _)) ▸ dt t x
  · intro t x
    exact (show c (t,x) = balanceRate (pressure T) u (t,x) from read (p _)) ▸ dt' t x

theorem Integrated.null_balance {L : ℝ} (h : Integrated T s u) (hL : 0 ≤ L) :
    cut (nullFlux T) L = initial (energy T) L - initial (current T) L - outgoing T s u L :=
  cut_eq (conserved h.test) hL

end SlabReadings

open SlabReadings

/-- Reconstruct the divergence from the two measured profiles. -/
def Spacelike.Current.withRates (j : Current) : Current :=
  { j with dt := temporal j.u, dx := spatial j.v }

theorem Spacelike.Current.rates_unique {j : Current} {B : Beam} {L : ℝ}
    (h : j.Along B L) : j.withRates = j := by
  have et : temporal j.u = j.dt := funext fun z => (h.time_deriv z.1 z.2).deriv
  have ex : spatial j.v = j.dx := funext fun z => (h.space_deriv z.1 z.2).deriv
  rw [withRates,et,ex]

end Theory
