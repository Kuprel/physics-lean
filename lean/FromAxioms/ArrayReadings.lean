import FromAxioms.ChiralArrays

/-!
# Five readings of one chiral matter list

The pickup arrays see the two flat weak settings. Three dark-port
measurements separate pure colour, colour mixed with hypercharge, and
the gravitational trace. Only a neighbourhood of zero rotation is
used. Phase return is a separate calibration, needed to remove
finite-size rounding but not to establish the measure identity.
-/
namespace FromAxioms
noncomputable section
open Filter Topology SourceNode Charges AnomalyTraces ChiralMeasure PolarizationRates

namespace ArrayReadings

/-- The unrotated reference at the other port has amplitude one. -/
def dark (z : ℂ) : ℝ := TransitionMeter.click (z - 1)

theorem ref (z : ℂ) : dark z = 0 ↔ z = 1 := by
  have zero : TransitionMeter.click 0 = 0 := by simp [TransitionMeter.click]
  unfold dark
  rw [← zero,TransitionMeter.same]
  simp [sub_eq_zero]

/-- The rotation applied to each mode has angle θ divided by the
squared area. Compare the count at fixed θ as area increases. -/
def scan (R : Regulator) (D : ChiralRegulator.Background) (l : List Kind)
    (a b t : ℝ) : Prop :=
  ∀ᶠ θ : ℝ in 𝓝 0, Tendsto (fun n => dark (measure R D n a b 0 t θ l)) atTop (𝓝 0)

end ArrayReadings

open ArrayReadings

def SourceNode.A19.phaseReturn (l : List Kind) : Prop :=
  ∀ k ∈ l, ∃ m, dark (rotation k.Y (2 * Real.pi * area m)) = 0

/-- One regulator and the same list in all three settings. The
nonflat comparison need not use a prescribed index. -/
def SourceNode.A19.chiralTest (l : List Kind) : Prop :=
  ∃ (R : Regulator) (D : ChiralRegulator.Background), ChiralRegulator.index D ≠ 0 ∧
    scan R MeasureWard.flat l 1 1 0 ∧ scan R MeasureWard.flat l 1 0 1 ∧ scan R D l 0 0 1

namespace ArrayReadings

variable {l : List Kind} {A B : ArrayProbe}

theorem periods (h : A19.phaseReturn l) :
    ∀ k ∈ l, ∃ m, rotation k.Y (2 * Real.pi * area m) = 1 := by
  intro k hk
  obtain ⟨m,hm⟩ := h k hk
  exact ⟨m,(ref _).mp hm⟩

theorem chiral_flux_balance (pickup : A19.polarization A B l) (h : A19.phaseReturn l) :
    FluxPump.admits l 0 0 ∧ FluxPump.admits l 0 1 :=
  ChiralArrays.flux_of_periods pickup (periods h)

theorem frame_detector_sources {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} (D : TransitionMeter.Meter O)
    (pickup : A19.polarization A B l) (h : A19.phaseReturn l) :
    FrameDetector.probe D l 0 ∧ FrameDetector.probe D l 1 :=
  ChiralArrays.detector_sources D pickup (periods h)

/-- An interval of small angles determines the generator without a
choice of logarithm or an assumption on any finite determinant. -/
theorem generator {q : ℝ} (h : ∀ᶠ θ : ℝ in 𝓝 0, rotation q θ = 1) : q = 0 := by
  have d : HasDerivAt (rotation q) (Complex.I * q) 0 := by
    unfold ChiralMeasure.rotation
    simpa using! ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (Complex.I * q)).cexp
  have z := d.unique ((hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq h)
  simpa using (mul_eq_zero.mp z).resolve_left Complex.I_ne_zero

theorem coefficient {R : Regulator} {D : ChiralRegulator.Background} {a b t : ℝ}
    (h : scan R D l a b t) : anomaly l a b 0 t (ChiralRegulator.index D) = 0 := by
  apply generator
  filter_upwards [h] with θ test
  apply (ref _).mp
  have c : Continuous dark := TransitionMeter.continuous.comp (continuous_id.sub continuous_const)
  exact tendsto_nhds_unique (c.continuousAt.tendsto.comp (ChiralMeasure.limit R D a b 0 t θ l))
    test

/-- The traceless diagonal (a,b,-a-b) has only one pure cubic
coefficient. The weak pair makes no contribution to this coefficient. -/
theorem pure_colour (l : List Kind) (a b u : ℝ) :
    anomaly l a b u 0 0 = (a*b*(a+b)/2) * anomaly l 1 1 0 0 0 := by
  induction l with
  | nil => simp [anomaly]
  | cons k l ih =>
    have step : weights k (fun x => x^3 + 0*x) a b u 0 =
        (a*b*(a+b)/2) * weights k (fun x => x^3 + 0*x) 1 1 0 0 := by
      unfold weights
      split_ifs <;> ring
    simp only [anomaly,List.map_cons,List.sum_cons] at ih ⊢
    rw [step,ih]
    ring

theorem cancellation (hl : Allowed l) (pickup : A19.polarization A B l)
    (h : A19.chiralTest l) : Cancel l := by
  obtain ⟨R,D,hi,c,s,g⟩ := h
  have pc : anomaly l 1 1 0 0 0 = 0 := by
    simpa [MeasureWard.flat,ChiralRegulator.index] using coefficient c
  have pure (a b u : ℝ) : anomaly l a b u 0 0 = 0 := by rw [pure_colour,pc,mul_zero]
  have hs : anomaly l 1 0 0 1 0 = 0 := by
    simpa [MeasureWard.flat,ChiralRegulator.index] using coefficient s
  have hg := coefficient g
  obtain ⟨left,right⟩ := TorusReadings.polarization_intensities pickup
  have flatZero {P : ArrayProbe} {u : ℝ} (e : unchanged P l u) :
      anomaly l 0 0 u 1 0 = 0 :=
    (flat_iff P _ _).mp (measured
      (fun n => intensity (P.detector n) (charge P l u n) (P.offset n))
      (e _ (Or.inl rfl)) (e _ (Or.inr rfl)))
  have h₀ := flatZero left
  have h₁ := flatZero right
  rw [polynomial l hl, pure] at hs hg h₀ h₁
  apply (cancel_iff l hl).mpr
  refine ⟨pure,by linarith,by linarith,?_,by linarith⟩
  exact (mul_eq_zero.mp (show ChiralRegulator.index D * gravitySum l = 0 by
    linarith)).resolve_left hi

/-- The limiting measure is invariant for *every* regulator and
every pair of backgrounds, even if their indices coincide. -/
theorem chiral_measure_invariance (hl : Allowed l) (pickup : A19.polarization A B l)
    (h : A19.chiralTest l) (R : Regulator) (U V : ChiralRegulator.Background) :
    consistent R U V l := by
  have z := cancellation hl pickup h
  intro a b u t
  exact ⟨(invariant_iff _ _ _ _ _ _ _).mpr (z _ _ _ _ _),
    (invariant_iff _ _ _ _ _ _ _).mpr (z _ _ _ _ _)⟩

theorem scan_of_cancel (h : Cancel l) (R : Regulator) (D : ChiralRegulator.Background)
    (a b t : ℝ) : scan R D l a b t := by
  apply Eventually.of_forall
  intro θ
  have c : Continuous dark := TransitionMeter.continuous.comp (continuous_id.sub continuous_const)
  have lim := (c.tendsto (rotation (anomaly l a b 0 t (ChiralRegulator.index D)) θ)).comp
    (ChiralMeasure.limit R D a b 0 t θ l)
  rw [h,show rotation 0 θ = 1 by simp [ChiralMeasure.rotation],(ref 1).mpr rfl] at lim
  exact lim

theorem sums (hl : Allowed l) (pickup : A19.polarization A B l) (h : A19.chiralTest l) :
    Consistent l := by
  have inv := chiral_measure_invariance hl pickup h
  obtain ⟨R,D,hi,_⟩ := h
  have diff : ChiralRegulator.index D ≠ ChiralRegulator.index MeasureWard.flat := by
    simpa [ChiralRegulator.index,MeasureWard.flat] using hi
  exact ChiralMeasure.gauge_anomaly_cancellation R D MeasureWard.flat l hl diff
    (inv R D MeasureWard.flat)

open ChargeTests

theorem flux_family {m : ℕ} (hm : 0 < m) {q r : ℝ}
    (pickup : A19.polarization A B (copies m (family q r)))
    (h : A19.phaseReturn (copies m (family q r))) : Consistent (family q r) := by
  obtain ⟨a,b⟩ := chiral_flux_balance pickup h
  exact FluxPump.gauge_anomaly_cancellation hm a b

theorem detector_family {W : Type*} [AddCommGroup W] [Module ℝ W]
    {O : ModelOperations.Operations W} (D : TransitionMeter.Meter O)
    {m : ℕ} (hm : 0 < m) {q r : ℝ} (pickup : A19.polarization A B (copies m (family q r)))
    (h : A19.phaseReturn (copies m (family q r))) : Consistent (family q r) := by
  obtain ⟨a,b⟩ := frame_detector_sources D pickup h
  exact FrameDetector.gauge_anomaly_cancellation D hm a b

end ArrayReadings
end
end FromAxioms
