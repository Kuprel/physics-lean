import math.VacuumShifts
import math.VacuumEnergy

/-!
# A smooth null pulse and simultaneous limits of both metric measurements
-/
namespace Theory.VacuumShifts
noncomputable section
open Curvature VacuumPulse VacuumExpansion VacuumEnergy VacuumSource Filter Set
open Schwarzschild (frame constFn)
open scoped Topology

/-- Keep the prescribed cosmological coefficient fixed. -/
def rateAt (Λ : ℝ) := Real.sqrt (Λ/3)

variable {G M Λ H χ : ℝ}

theorem rate_pos (hΛ : 0 < Λ) : 0 < rateAt Λ :=
  Real.sqrt_pos.mpr (by positivity)

theorem rate_eq (hΛ : 0 < Λ) : 3 * rateAt Λ ^ 2 = Λ := by
  rw [rateAt,Real.sq_sqrt (by positivity)]
  ring

theorem radius_law (G M H : ℝ) (x : Point) :
    sectional (metric G M H) (inv G M H) x =
      H^2 + 2*G*M*Real.smoothTransition (x 0) / (Real.exp (x 1))^3 := by
  unfold sectional metric inv lapseFn
  rw [(chart G M H).angular]
  rw [show (2 : F) = constFn 2 from (map_ofNat _ 2).symm]
  simp [SphericalVacuum.metricF,constFn,mass,profile,along,SphericalVacuum.U,
    SphericalVacuum.R,AntiDeSitter.expCoord,Schwarzschild.sine,Real.exp_neg]
  have hn := (Real.cosh_pos (x 2)).ne'
  field_simp

/-- An event with any angular coordinates and positive areal radius.
The chart's second coordinate is logarithmic. -/
def event (v r θ φ : ℝ) : Point := ![v,Real.log r,θ,φ]

theorem at_event (G M H v θ φ : ℝ) {r} (hr : 0 < r) :
    sectional (metric G M H) (inv G M H) (event v r θ φ) =
      H^2 + 2*G*M*Real.smoothTransition v / r^3 := by
  simp [radius_law,event,Real.exp_log hr]

theorem exterior_radius (hH : 0 < H) {t r : ℝ} (ht : 0 < t)
    (hr : shellRadius H t 1 ≤ r) : 1 ≤ nullCoord H t r := by
  have hp := radius_pos hH (show 0 < t+1 by linarith)
  exact (null_radius hH t 1) ▸
    (increasing hH t).monotoneOn (mem_Ioi.mpr hp) (mem_Ioi.mpr (hp.trans_le hr)) hr

/-- A solution at the original Λ, for every bare level. -/
def pulseAt (G M : ℝ) (hΛ : 0 < Λ) (b : ℝ) : State G Λ b where
  g := metric G M (rateAt Λ)
  gi := inv G M (rateAt Λ)
  φ := phase
  ρ := density M
  solves := (fixes_background b).mpr (rate_eq hΛ).symm

def excess {a : ℝ} (u w : State G Λ a) (x : Point) :=
  sectional u.g u.gi x - sectional w.g w.gi x

theorem tidal (G M : ℝ) (hΛ : 0 < Λ) (b v θ φ : ℝ) {r} (hr : 0 < r) :
    excess (pulseAt G M hΛ b) (pulseAt G 0 hΛ b) (event v r θ φ) =
      2*G*M*Real.smoothTransition v / r^3 := by
  dsimp only [excess,pulseAt]
  rw [at_event _ _ _ _ _ _ hr,at_event _ _ _ _ _ _ hr]
  ring

/-- These are measurements on states solving the shifted equations.
First take the proper-time expansion limit at the fixed bare level. -/
def readings (G M : ℝ) (hΛ : 0 < Λ) (χ v r θ φ b : ℝ) : ℝ × ℝ :=
  let u := pulseAt G M hΛ b
  (limUnder atTop (expansion u.g (rateAt Λ) χ),
    excess u (pulseAt G 0 hΛ b) (event v r θ φ))

/-- The clock correction vanishes on every comoving worldline with
positive label, including those never entering the empty interior. -/
theorem clock_limit (G M : ℝ) (hH : 0 < H) (hχ : 0 < χ) :
    Tendsto (clockRate (metric G M H) H χ) atTop (𝓝 1) := by
  let r (t) := comoving H t χ
  have hr (t) : 0 < r t := mul_pos (Real.exp_pos _) hχ
  have er : Tendsto r atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hH)).atTop_mul_const hχ
  let e (t) := Real.smoothTransition (nullCoord H t (r t)) / r t * ((1+H*r t)⁻¹)^2
  have he : Tendsto e atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (er.const_div_atTop 1) (fun t => ?_) (fun t => ?_)
    · exact mul_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (hr t).le) (sq_nonneg _)
    have hd : 1 ≤ 1+H*r t := le_add_of_nonneg_right (mul_nonneg hH.le (hr t).le)
    have hd' : ((1+H*r t)⁻¹)^2 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1+H*r t)) (inv_le_one_of_one_le₀ hd)
    exact (mul_le_of_le_one_right (div_nonneg (Real.smoothTransition.nonneg _) (hr t).le)
      hd').trans (div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) (hr t).le)
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub (he.const_mul (2*G*M))).sqrt
  rw [mul_zero,sub_zero,Real.sqrt_one] at h
  apply h.congr
  intro t
  dsimp only [clockRate]
  rw [pullback G M hH t hχ 1 0]
  have hn : 1 + H*r t ≠ 0 := by have := hr t; positivity
  have d : H*r t/(1+H*r t)-1 = -(1+H*r t)⁻¹ := by field_simp; ring
  simp only [mul_one,mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,one_pow,← show r t = comoving H t χ from rfl,d,neg_sq,e]
  congr 1
  ring

theorem expansion_all (G M : ℝ) (hH : 0 < H) (hχ : 0 < χ) :
    Tendsto (expansion (metric G M H) H χ) atTop (𝓝 H) := by
  have h := (tendsto_const_nhds (x:=H)).div (clock_limit G M hH hχ) one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro t
  rw [expansion,scale_eq G M H hχ,(((hasDerivAt_id' t).const_mul H).exp).deriv]
  simp only [mul_one]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl


theorem fixed_readings (G M : ℝ) (hΛ : 0 < Λ) (hχ : 0 < χ)
    {v r : ℝ} (hv : 1 ≤ v) (hr : 0 < r) (θ φ b : ℝ) :
    readings G M hΛ χ v r θ φ b = (rateAt Λ, 2*G*M/r^3) := by
  refine Prod.ext (expansion_all G M (rate_pos hΛ) hχ).limUnder_eq ?_
  dsimp only [readings]
  rw [tidal G M hΛ b v θ φ hr,Real.smoothTransition.one_of_one_le hv,mul_one]

/-- This works for every filter, in particular for every sequence
K → ∞ and n → ∞ in any relative order. No limit of the sum is used. -/
theorem joint_limit {ι : Type*} (l : Filter ι) (G M : ℝ) (hΛ : 0 < Λ) (hχ : 0 < χ)
    {v r : ℝ} (hv : 1 ≤ v) (hr : 0 < r)
    (θ φ a : ℝ) (b : ℕ → ℝ → ℝ) (K : ι → ℝ) (n : ι → ℕ) :
    Tendsto (fun i => readings G M hΛ χ v r θ φ (a + offset b (K i) (n i)))
      l (𝓝 (rateAt Λ, 2*G*M/r^3)) :=
  tendsto_const_nhds.congr fun _ => (fixed_readings G M hΛ hχ hv hr θ φ _).symm

/-- Even the comoving time may run to infinity at the same time as
the two regulators. Radius is the fixed radius of the curvature test. -/
theorem simultaneous {ι : Type*} {l : Filter ι} (G M : ℝ) (hΛ : 0 < Λ) (hχ : 0 < χ)
    {v r : ℝ} (hv : 1 ≤ v) (hr : 0 < r)
    (θ φ a : ℝ) (b : ℕ → ℝ → ℝ) (K : ι → ℝ) (n : ι → ℕ)
    {t : ι → ℝ} (ht : Tendsto t l atTop) :
    Tendsto (fun i =>
      let z := a + offset b (K i) (n i)
      let u := pulseAt G M hΛ z
      (expansion u.g (rateAt Λ) χ (t i), excess u (pulseAt G 0 hΛ z) (event v r θ φ)))
      l (𝓝 (rateAt Λ, 2*G*M/r^3)) := by
  refine ((expansion_all G M (rate_pos hΛ) hχ).comp ht).prodMk_nhds ?_
  apply tendsto_const_nhds.congr
  intro i
  exact (congrArg Prod.snd (fixed_readings G M hΛ hχ hv hr θ φ
    (a + offset b (K i) (n i)))).symm

/-- A divergent sum in which every term depends on the cutoff. -/
theorem repeated_quartic {ι : Type*} {l : Filter ι} {K : ι → ℝ}
    (hK : Tendsto K l atTop) (n : ι → ℕ) :
    Tendsto (fun i => offset (fun _ => cutoffEnergy) (K i) (n i)) l atTop := by
  refine tendsto_atTop_mono (f:=fun i => cutoffEnergy (K i)) ?_ (divergent.comp hK)
  intro i
  simp only [offset,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
    (by rw [quartic]; positivity))


/-- In the vacuum outside the expanding annulus, the angular excess
is positive at every finite positive areal radius. In the empty interior
it is zero. -/
theorem exterior_shell (hG : 0 < G) (hM : 0 < M) (hΛ : 0 < Λ)
    (b : ℝ) {t r : ℝ} (ht : 0 < t) (hr : shellRadius (rateAt Λ) t 1 < r)
    (θ φ : ℝ) :
    let v := nullCoord (rateAt Λ) t r
    let x := event v r θ φ
    (density M).val x = 0 ∧
    excess (pulseAt G M hΛ b) (pulseAt G 0 hΛ b) x = 2*G*M/r^3 ∧ 0 < 2*G*M/r^3 := by
  intro v x
  have hH := rate_pos hΛ
  have hp := radius_pos hH (show 0 < t+1 by linarith)
  have hv : 1 < v := (null_radius hH t 1) ▸
    increasing hH t (mem_Ioi.mpr hp) (mem_Ioi.mpr (hp.trans hr)) hr
  refine ⟨supported M x (.inr hv),?_,by have := hp.trans hr; positivity⟩
  rw [tidal _ _ _ _ _ _ _ (hp.trans hr),Real.smoothTransition.one_of_one_le hv.le,mul_one]

theorem empty_interior (G M : ℝ) (hΛ : 0 < Λ) (b θ φ : ℝ)
    {v r : ℝ} (hv : v ≤ 0) (hr : 0 < r) :
    excess (pulseAt G M hΛ b) (pulseAt G 0 hΛ b) (event v r θ φ) = 0 := by
  rw [tidal _ _ _ _ _ _ _ hr,Real.smoothTransition.zero_of_nonpos hv,mul_zero,zero_div]

/-- One metric and one dust field work for all regulators at the fixed
value of Λ. All phase and metric fields have type SmoothFn 4. -/
theorem null_dust_vacuum_shift (hG : 0 < G) (hM : 0 < M) (hΛ : 0 < Λ) :
    let H := rateAt Λ
    0 < H ∧ 3*H^2 = Λ ∧
    (∀ x, ∃ e : Point ≃ₗ[ℝ] Point, ∀ X : Point,
      (∑ i, ∑ j, (metric G M H i j).val x * e X i * e X j) =
        -(X 0)^2 + (X 1)^2 + (X 2)^2 + (X 3)^2) ∧
    (∀ x, 0 ≤ (density M).val x) ∧
    (∀ r > 0, (∫ v in (0 : ℝ)..1, 4 * Real.pi * r^2 * (density M).val (atRadius v r)) = M) ∧
    (∀ t > 0, (∃ r > 0, 0 < (density M).val (atRadius (nullCoord H t r) r)) ∧
      (∀ r > 0, r ∉ Icc (shellRadius H t 0) (shellRadius H t 1) →
        (density M).val (atRadius (nullCoord H t r) r) = 0)) ∧
    (∀ χ > 0, Tendsto (expansion (metric G M H) H χ) atTop (𝓝 H)) ∧
    ∀ (a : ℝ) (b : ℕ → ℝ → ℝ),
      (∀ K n, solutions frame Λ (8*Real.pi*G) (a + offset b K n) =
        solutions frame Λ (8*Real.pi*G) a ∧
        Equations frame (metric G M H) (inv G M H) phase (density M)
          Λ (8*Real.pi*G) (a + offset b K n)) ∧
      ∀ χ > 0, ∀ v ≥ 1, ∀ r > 0, ∀ θ φ,
        0 < 2*G*M/r^3 ∧
        (∀ K n, readings G M hΛ χ v r θ φ (a + offset b K n) = (H,2*G*M/r^3)) ∧
        ∀ (K : ℕ → ℝ) (n : ℕ → ℕ),
          Tendsto (fun i => readings G M hΛ χ v r θ φ (a + offset b (K i) (n i)))
            atTop (𝓝 (H,2*G*M/r^3)) := by
  intro H
  have hp := rate_pos hΛ
  refine ⟨hp,rate_eq hΛ,lorentzian G M H,VacuumPulse.positive hM,total_mass M,
    fun t ht => ⟨shell_nonempty hp hM ht,(localized M hp ht).2.2⟩,
    fun χ hχ => expansion_all G M hp hχ,fun a b => ⟨fun K n => ?_,?_⟩⟩
  · exact ⟨solution_sets ..,(pulseAt G M hΛ _).solves⟩
  intro χ hχ v hv r hr θ φ
  exact ⟨by positivity,fun K n => fixed_readings G M hΛ hχ hv hr θ φ _,
    joint_limit atTop G M hΛ hχ hv hr θ φ a b⟩


end
end Theory.VacuumShifts
