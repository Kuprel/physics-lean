import math.SlabSignals

/-!
# Opposite cuts of the same tensor field

Sampling the same diagonal in opposite directions determines both null
energy profiles from one continuous tensor. Their sign only needs to be
checked in one direction. The Jacobi equation controls the shear away
from singular cuts. These facts give a common focusing allowance.
-/
namespace Theory.SlabReadings
noncomputable section
open Real Set MeasureTheory Spacelike LightSheets NullSlabFlux
  Bekenstein BekensteinMass EntropyReadings NullStress IsolatedSlab Matrix

section Profiles

variable {T : Stress} {B C : Beam} {G ℏ L : ℝ}

theorem nullFlux_continuous (h : Continuous T) : Continuous (nullFlux T) := by
  have eq : nullFlux T = fun z => (T z 0 0 + T z 0 1) + (T z 1 0 + T z 1 1) := by
    funext z
    simp [nullFlux,ray,Horizon.quad_vec]
  rw [eq]
  exact ((h.matrix_elem 0 0).add (h.matrix_elem 0 1)).add
    ((h.matrix_elem 1 0).add (h.matrix_elem 1 1))

theorem sampled_energy (h : Continuous T) (sample : ∀ x ∈ Icc 0 L, B.T x = T (x,x)) :
    ContinuousOn B.energy (Icc 0 L) := by
  have d : Continuous (fun x : ℝ => nullFlux T (x,x)) :=
    (nullFlux_continuous h).comp (continuous_id.prodMk continuous_id)
  refine d.continuousOn.congr fun x hx => ?_
  rw [Beam.energy,sample x hx]
  rfl

theorem reflected (outward : ∀ x ∈ Icc 0 L, B.T x = T (x,x))
    (inward : ∀ x ∈ Icc 0 L, C.T (L-x) = T (x,x)) (x : ℝ) (hx : x ∈ Icc 0 L) :
    C.energy x = B.energy (L-x) := by
  have h : L-x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have rev := inward (L-x) h
  rw [sub_sub_cancel] at rev
  rw [Beam.energy,Beam.energy,rev,outward _ h]

theorem reflected_sign (rev : ∀ x ∈ Icc 0 L, C.energy x = B.energy (L-x)) :
    (∀ x ∈ Ioo 0 L, 0 ≤ C.energy x) ↔ ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x := by
  have inside (x : ℝ) (hx : x ∈ Ioo 0 L) : L-x ∈ Ioo 0 L :=
    ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  constructor
  · intro h x hx
    have bound := h _ (inside x hx)
    rwa [rev _ (Ioo_subset_Icc_self (inside x hx)),sub_sub_cancel] at bound
  · intro h x hx
    rw [rev _ (Ioo_subset_Icc_self hx)]
    exact h _ (inside x hx)

theorem energy_profiles (cont : Continuous T)
    (outward : ∀ x ∈ Icc 0 L, B.T x = T (x,x))
    (inward : ∀ x ∈ Icc 0 L, C.T (L-x) = T (x,x))
    (sign : ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x) :
    ContinuousOn B.energy (Icc 0 L) ∧ ContinuousOn C.energy (Icc 0 L) ∧
    ∀ x ∈ Ioo 0 L, 0 ≤ C.energy x := by
  have fwd := sampled_energy cont outward
  have rev := reflected outward inward
  refine ⟨fwd,?_,(reflected_sign rev).mpr sign⟩
  have h : ContinuousOn (fun x => B.energy (L-x)) (Icc 0 L) :=
    fwd.comp (f := fun x : ℝ => L-x) (s := Icc 0 L)
      (continuousOn_const.sub continuousOn_id)
      (fun _ hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
  exact h.congr rev

/-- At every regular point the Riccati equation gives differentiability
of the deformation matrix. No independent shear regularity is needed there. -/
theorem shear_continuous_at {x : ℝ} (h : Raychaudhuri.Deviation B.J B.V B.K x)
    (det : B.area x ≠ 0) : ContinuousAt (shearCost B) x := by
  have d := Raychaudhuri.riccati_of_jacobi B.J B.V B.K x h det
  have s : Continuous (Raychaudhuri.shear (m := 2)) := by
    unfold Raychaudhuri.shear
    have i := continuous_id (X := Screen)
    exact ((continuous_const (X := Screen) (y := (1/2 : ℝ))).smul (i.add i.matrix_transpose)).sub
      ((i.matrix_trace.div_const (↑(2 : ℕ))).smul (continuous_const (X := Screen) (y := (1 : Screen))))
  have sq : Continuous (fun M : Screen => (Raychaudhuri.shear M * Raychaudhuri.shear M).trace) :=
    (s.mul s).matrix_trace
  exact sq.continuousAt.comp (Raychaudhuri.continuousAt_of_hasDerivAt d)

/-- Only a singular final cut needs an extra check. -/
theorem shear_iff_at_cut (geom : OpticsTest B G L) :
    ContinuousOn (shearCost B) (Icc 0 L) ↔
    (B.area L = 0 → ContinuousWithinAt (shearCost B) (Icc 0 L) L) := by
  refine ⟨fun h _ => h L ⟨geom.length,le_rfl⟩,fun endpoint x hx => ?_⟩
  by_cases h : B.area x = 0
  · have eq : x = L := hx.2.eq_of_not_lt fun lt => (geom.regular x ⟨hx.1,lt⟩).ne' h
    subst x
    exact endpoint h
  exact (shear_continuous_at (geom.deviation x hx) h).continuousWithinAt

theorem slab (hG : 0 < G) (b : ProfileTest B L) (c : ProfileTest C L)
    (optics : B.withRate.Conditions G ℏ L) :
    Slab B.withRate G ℏ L (allowance B C G L) := by
  have cont {A : Beam} (h : ProfileTest A L) :
      ContinuousOn (focusingTerm A G) (Icc 0 L) :=
    h.shear.add ((continuousOn_const (c := 8 * π * G)).mul h.energy)
  have rev : ContinuousOn (fun x => focusingTerm C G (L-x)) (Icc 0 L) :=
    (cont c).comp (f := fun x : ℝ => L-x) (s := Icc 0 L)
      (continuousOn_const.sub continuousOn_id)
      (fun _ hx => ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
  refine ⟨optics,b.unit,b.parallel,((cont b).sup rev).div_const (8*π*G),?_⟩
  intro x hx
  refine ⟨add_nonneg (b.sign x hx).2 (mul_nonneg (by positivity) (b.sign x hx).1),?_⟩
  rw [allowance,mul_div_cancel₀ _ (by positivity : 8*π*G ≠ 0)]
  exact le_max_left _ _

theorem budgets (hG : 0 < G) (b : ProfileTest B L) (c : ProfileTest C L)
    (forward : B.withRate.Conditions G ℏ L) (back : C.withRate.Conditions G ℏ L) :
    Slab B.withRate G ℏ L (allowance B C G L) ∧
    Slab C.withRate G ℏ L (fun x => allowance B C G L (L-x)) := by
  have rev : (fun x => allowance B C G L (L-x)) = allowance C B G L := by
    funext x
    rw [allowance,allowance,sub_sub_cancel,max_comm]
  rw [rev]
  exact ⟨slab hG b c forward,slab hG c b back⟩

/-- When both scans sample the same stress, all excess comes from shear. -/
theorem allowance_excess (hG : 0 < G)
    (rev : ∀ x ∈ Icc 0 L, C.energy x = B.energy (L-x)) (x : ℝ) (hx : x ∈ Icc 0 L) :
    allowance B C G L x - B.energy x =
      max (shearCost B x) (shearCost C (L-x)) / (8*π*G) := by
  have h : L-x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have eq : C.energy (L-x) = B.energy x := by rw [rev _ h,sub_sub_cancel]
  change max (shearCost B x + 8*π*G*B.energy x)
    (shearCost C (L-x) + 8*π*G*C.energy (L-x)) / (8*π*G) - B.energy x = _
  rw [eq,max_add_add_right,add_div,mul_div_cancel_left₀ _ (by positivity : 8*π*G ≠ 0),
    add_sub_cancel_right]

end Profiles
end
end Theory.SlabReadings
