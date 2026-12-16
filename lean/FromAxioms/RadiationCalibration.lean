import FromAxioms.RadiationSheet
import FromAxioms.IsolatedSlab

/-!
# Controlled radiation and rest-frame measurements

For uniform radiation any constant future unit velocity works. A
cooling beam with a strictly positive lower bound on its local energy
scale also admits a thermal-length cut when sufficiently long.
-/
namespace FromAxioms.RadiationCalibration
noncomputable section
open Set Filter Real RadiationFluid

def uniform (a T : ℝ) (u : Four) : Profile := ⟨a,fun _ => T,fun _ => u⟩

theorem slow {a T : ℝ} (ha : 0 < a) (ht : 0 < T) {u : Four}
    (unit : Horizon.quad Horizon.eta u = -1) (future : u 0 < 0) (ℏ L : ℝ) :
    (uniform a T u).Slow ℏ L := by
  have pos := frequency_pos unit future
  refine ⟨ha,fun _ _ => ht,fun _ _ => unit,fun _ _ => future,
    fun _ _ => differentiableAt_const _,fun _ _ => differentiableAt_const _,?_,?_⟩
  · intro t _
    simp only [uniform,Profile.omega,deriv_const',abs_zero,mul_zero]
    positivity
  · intro t _
    change ℏ * |deriv (fun _ : ℝ => frequency u) t| ≤ T * frequency u ^ 2
    simp only [deriv_const',abs_zero,mul_zero]
    positivity

theorem cut {P : Profile} {ℏ L w : ℝ} (hh : 0 < ℏ) (hw : 0 < w)
    (length : ℏ < π * L * w)
    (warm : ∀ x ∈ Ioo 0 L, w ≤ P.temp x * P.omega x)
    (cool : AntitoneOn P.energy (Ioo 0 L)) (pos : ∀ x ∈ Ioo 0 L, 0 ≤ P.energy x) :
    ∃ c, Cut P ℏ L c := by
  let c := ℏ / (π*w)
  have hc : c ∈ Ioo 0 L := by
    refine ⟨by unfold c; positivity,(div_lt_iff₀ (by positivity : 0 < π*w)).mpr ?_⟩
    linarith
  refine ⟨c,hc,?_,?_⟩
  · intro x hx
    have h : x ∈ Ioo 0 L := ⟨hx.1,hx.2.trans hc.2⟩
    linarith [cool h hc hx.2.le,pos x h]
  · calc
      ℏ = π * c * w := by unfold c; field_simp
      _ ≤ π * c * (P.temp c * P.omega c) :=
        mul_le_mul_of_nonneg_left (warm c hc) (mul_nonneg pi_pos.le hc.1.le)
      _ = _ := by ring

theorem uniform_cut {a T ℏ L : ℝ} (ha : 0 < a) (ht : 0 < T) (hh : 0 < ℏ)
    {u : Four} (unit : Horizon.quad Horizon.eta u = -1) (future : u 0 < 0)
    (long : ℏ < π * L * (T * frequency u)) :
    (uniform a T u).Slow ℏ L ∧ ∃ c, Cut (uniform a T u) ℏ L c := by
  have pos := frequency_pos unit future
  refine ⟨slow ha ht unit future ℏ L,cut hh (mul_pos ht pos) long
    (fun _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) ?_⟩
  intro x _
  rw [Profile.energy_eq,Profile.flux_eq]
  simp only [Profile.omega,uniform,entropyDensity]
  positivity

section Slab
open MeasureTheory IsolatedSlab NullSlabFlux NullStress LightSheets
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {L : ℝ} (D : Body μ L)

/-- Side channels can exchange energy and momentum. Pairwise
antisymmetry suffices, without pointwise vanishing of the side flux. -/
theorem isolated (J : X → X → ℝ) (finite : Integrable (Function.uncurry J) (μ.prod μ))
    (exchange : ∀ y z, J y z = -J z y)
    (side : ∀ᵐ y ∂μ, through (D.sideE y - D.sideP y) L = ∫ z, J y z ∂μ)
    (endcap : ∀ᵐ y ∂μ, ∀ t ∈ Icc 0 L,
      NullStress.current (D.T y) (t,L) = 0 ∧ NullStress.pressure (D.T y) (t,L) = 0)
    (rest : AtRest D.momentum) {B : X → Beam} (sample : D.Samples B) :
    D.Isolated ∧ (∫ y, (∫ x in (0:ℝ)..L, (B y).energy x) ∂μ) = mass D.momentum := by
  have hi := D.isolated endcap (D.internal J finite exchange side)
  exact ⟨hi,sample.measured hi rest⟩

end Slab
end
end FromAxioms.RadiationCalibration
