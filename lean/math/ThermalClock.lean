import math.HeatReadings

/-!
# The clock and orientation of a radiation profile

A unit timelike velocity cannot change time orientation continuously.
A strict lower frequency window then forces positive temperature, even
at the endpoints. The integrated local frequency supplies the clock.
-/
namespace Theory.HeatReadings
noncomputable section
open Real RadiationFluid Filter Topology Set MeasureTheory
open scoped Interval

variable {P : Profile} {L : ℝ}

theorem time_orientation (unit : ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1)
    (vel : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t) (start : P.u 0 0 < 0) :
    ∀ t ∈ Icc 0 L, P.u t 0 < 0 := by
  intro t ht
  by_contra! nonneg
  have c : ContinuousOn (fun r => P.u r 0) (Icc 0 t) := by
    intro r hr
    have hu := (vel r (Icc_subset_Icc_right ht.2 hr)).continuousAt
    exact (continuousAt_pi.mp hu 0).continuousWithinAt
  obtain ⟨r,hr,z⟩ := intermediate_value_Icc ht.1 c (show (0:ℝ) ∈ Icc _ _ from ⟨start.le,nonneg⟩)
  have eq := unit r (Icc_subset_Icc_right ht.2 hr)
  change P.u r 0 = 0 at z
  simp [Horizon.quad,Horizon.eta,Matrix.mulVec,dotProduct,Fin.sum_univ_four,z] at eq
  nlinarith [sq_nonneg (P.u r 1),sq_nonneg (P.u r 2),sq_nonneg (P.u r 3)]

theorem warm_of_window (len : 0 < L)
    (unit : ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1)
    (vel : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t)
    (temp : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t)
    (future : ∀ t ∈ Icc 0 L, P.u t 0 < 0)
    {w : ℝ} (pos : 0 < w) (lower : ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t) :
    ∀ t ∈ Icc 0 L, 0 < P.temp t := by
  have c : ContinuousOn (fun t => P.temp t * P.omega t) (closure (Ioo 0 L)) := by
    rw [closure_Ioo len.ne]
    intro t ht
    exact ((temp t ht).continuousAt.mul
      (RadiationReadings.frequency (vel t ht)).continuousAt).continuousWithinAt
  intro t ht
  have h := le_on_closure (f := fun _ => w) lower continuousOn_const c
    (show t ∈ closure (Ioo 0 L) by rwa [closure_Ioo len.ne])
  exact pos_of_mul_pos_left (pos.trans_le h) (frequency_pos (unit t ht) (future t ht)).le

def clock (P : Profile) (ℏ t : ℝ) := ∫ r in (0:ℝ)..t, P.temp r * P.omega r / ℏ

theorem clock_rate (ℏ : ℝ) (temp : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t)
    (vel : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t) (t : ℝ) (ht : t ∈ Ioo 0 L) :
    HasDerivAt (clock P ℏ) (P.temp t * P.omega t / ℏ) t := by
  let f (r : ℝ) := P.temp r * P.omega r / ℏ
  have c (r : ℝ) (hr : r ∈ Icc 0 L) : ContinuousAt f r :=
    ((temp r hr).continuousAt.mul
      (RadiationReadings.frequency (vel r hr)).continuousAt).div_const ℏ
  have on : ContinuousOn f (Icc 0 L) := fun r hr => (c r hr).continuousWithinAt
  have hi : ContinuousOn f (uIcc 0 t) := by
    rw [uIcc_of_le ht.1.le]
    exact on.mono (Icc_subset_Icc_right ht.2.le)
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (on.mono Ioo_subset_Icc_self) t ht)
    (c t (Ioo_subset_Icc_self ht))

theorem tensor_symmetric (P : Profile) (t : ℝ) : (P.tensor t).IsSymm := by
  have he : Horizon.eta.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  exact (show (Matrix.vecMulVec (P.u t) (P.u t)).IsSymm from
    Matrix.IsSymm.ext fun _ _ => mul_comm _ _).smul _ |>.add (he.smul _)

theorem profile_of_scans (ℏ : ℝ) (hh : 0 < ℏ)
    (coefficient : 0 < P.a) (unit : ∀ t ∈ Icc 0 L, Horizon.quad Horizon.eta (P.u t) = -1)
    (start : P.u 0 0 < 0)
    (temp : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t)
    (vel : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t)
    (tempBound : ∀ t ∈ Ioo 0 L, follows P.temp (clock P ℏ) t)
    (freqBound : ∀ t ∈ Ioo 0 L, follows P.omega (clock P ℏ) t)
    {w : ℝ} (duration : ℏ < π * L * w) (pos : 0 < w)
    (lower : ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t) : P.Slow ℏ L := by
  have len : 0 < L :=
    pos_of_mul_pos_right (pos_of_mul_pos_left (hh.trans duration) pos.le) pi_pos.le
  have future := time_orientation unit vel start
  have warm := warm_of_window len unit vel temp future pos lower
  apply RadiationReadings.radiation_profile hh
  refine ⟨coefficient,warm,unit,future,fun t ht => ⟨temp t ht,vel t ht⟩,
    clock P ℏ,fun t ht => ?_⟩
  have h := Ioo_subset_Icc_self ht
  exact ⟨clock_rate ℏ temp vel t ht,tracking (warm t h) (tempBound t ht),
    tracking (frequency_pos (unit t h) (future t h)) (freqBound t ht)⟩

theorem cut_of_window {ℏ w : ℝ} (hh : 0 < ℏ) (pos : 0 < w)
    (duration : ℏ < π * L * w) (lower : ∀ t ∈ Ioo 0 L, w ≤ P.temp t * P.omega t)
    (rise : ∀ t ∈ Ioo 0 L, ∀ u ∈ Ioo 0 t, brightness P t ≤ 2 * brightness P u) :
    ∃ c, Cut P ℏ L c := by
  apply RadiationReadings.choose hh pos duration lower
  intro t ht u hu
  rw [intensity,intensity]
  linarith [rise t ht u hu]

/-- A ratio of populations already exhibits positive rates satisfying
the balance equation. They do not have to be supplied as extra data. -/
theorem rates_iff (A : RindlerReadings.Probe) (T : ℝ) :
    rates A T ↔ ∃ j, ∀ i, A.p 0 j / A.p 0 i = exp ((A.energy i - A.energy j)/T) := by
  constructor
  · rintro ⟨j,lab⟩
    refine ⟨j,fun i => ?_⟩
    obtain ⟨u,v,_,hv,balance,ratio⟩ := lab i
    rw [← ratio,div_eq_div_iff (A.pos 0 i).ne' hv.ne',balance.symm,mul_comm]
  · rintro ⟨j,h⟩
    exact ⟨j,fun i => ⟨_,_,A.pos 0 j,A.pos 0 i,mul_comm _ _,h i⟩⟩

end
end Theory.HeatReadings
