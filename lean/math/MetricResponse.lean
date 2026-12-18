import math.WeakFieldPackets
import math.WeakProfile
import math.SpinTwoDynamics

/-!
# The physical metric response and its momentum spectrum

Normalize K by K h = T/2. The independent connection variation fixes
this response for every symmetric perturbation and every source. The
regularity and spectral tests below require neither a smoothness hypothesis
on K nor a hypothesis putting formal modes in the physical spectrum.
-/

namespace Theory.MetricResponse
noncomputable section
open WeakField GravitonMomentum Forces VariationalResponse Filter Topology
  SpinTwoMode

def response (κ : ℝ) : Symbol := profile 1 1 (fun _ => (4*κ)⁻¹)

theorem regular (κ : ℝ) : Regular (response κ) :=
  regular_profile 1 1 contDiffAt_const

theorem smooth (κ : ℝ) : ContDiffAt ℝ 4 (response κ) 0 := (regular κ).smooth

theorem value (κ : ℝ) (k : WeakField.Vec) (h : Field) :
    response κ k h = (4*κ)⁻¹ • candidate 1 (-1) 1 (-1) 1 k h := rfl

variable {κ : ℝ} {h T : Field}

/-- The source equation agrees with simultaneous variation of the
metric and connection, including the coupling coefficient. -/
theorem source (hκ : κ ≠ 0) (k x : WeakField.Vec) (hh : Sym h) (hT : Sym T) :
    (∃ C, Extremum κ k T h C x) ↔ response κ k h = (1/2 : ℝ) • T := by
  rw [eliminate hκ hh hT,value,inv_smul_eq_iff₀ (by positivity : 4*κ ≠ 0),smul_smul,
    show (4*κ)*(1/2) = 2*κ by ring]

theorem unique (hκ : κ ≠ 0) (K : Symbol) (hs : Symmetric K)
    (hK : ∀ (k x : WeakField.Vec) (h T : Field), Sym h → Sym T →
      ((∃ C, Extremum κ k T h C x) ↔ K k h = (1/2 : ℝ) • T))
    (k : WeakField.Vec) (hh : Sym h) : K k h = response κ k h := by
  have hT : Sym ((2 : ℝ) • K k h) := fun i j => by
    simp only [Pi.smul_apply,hs k h hh i j]
  have he : K k h = (1/2 : ℝ) • ((2 : ℝ) • K k h) := by rw [smul_smul,one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul]
  exact he.trans ((source hκ k 0 hh hT).mp ((hK k 0 _ _ hh hT).mpr he)).symm

theorem quadratic_limit (κ : ℝ) (k : WeakField.Vec) (hh : Sym h) :
    leading (response κ) k h = response κ k h := by
  have R := regular κ
  have c : Continuous (fun A : Op => A h) := by fun_prop
  have e := (c.tendsto _).comp (R.limit k)
  simp only [Function.comp_def,quotient,_root_.smul_apply,_root_.sub_apply,
    R.constant hh,sub_zero,R.leading_term k hh] at e
  apply tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hs : response κ (t • k) h = t^2 • response κ k h := by
    rw [value,value,smul_comm (t^2)]
    exact congrArg ((4*κ)⁻¹ • ·) (funext fun i => funext fun j =>
      PremiseLinks.candidate_two_derivatives _ _ _ _ _ t k h i j)
  exact hs ▸ inv_smul_smul₀ (pow_ne_zero 2 hp.ne') _

theorem free_mode (hκ : κ ≠ 0) (k : WeakField.Vec) (h : Field) :
    Free (response κ) k h ↔ SpinTwoSpectrum.Mode 1 (-1) 1 (-1) 1 k h := by
  refine Iff.trans ((regular κ).free_iff k h) ?_
  have e (hh : Sym h) : leading (response κ) k h = 0 ↔ candidate 1 (-1) 1 (-1) 1 k h = 0 := by
    rw [quadratic_limit κ k hh,value,smul_eq_zero]
    exact or_iff_right (by positivity)
  exact ⟨fun m => ⟨m.1,(e m.1).mp m.2.1,m.2.2⟩,
    fun m => ⟨m.1,(e m.1).mpr m.2.1,m.2.2⟩⟩
end
end Theory.MetricResponse

namespace Theory.MetricResponse
noncomputable section
open WeakField GravitonMomentum Forces VariationalResponse Filter Topology
  SpinTwoMode

variable {κ : ℝ} {h T : Field}

theorem covers (hκ : κ ≠ 0) : CoversWaves (response κ) gravitons := by
  have hs : SpinTwoSpectrum.Stable 1 (-1) 1 (-1) 1 :=
    (SpinTwoSpectrum.stable_iff einstein_passes.1).mpr
      ⟨one_ne_zero,(Reciprocity.reciprocal_iff _ _ _ _ _).mpr rfl⟩
  exact fun k h hm => PhysicalSpinTwo.graviton_coverage einstein_passes.1 hs k h
    ((free_mode hκ k h).mp hm)

theorem physical (hκ : κ ≠ 0) :
    Regular (response κ) ∧ CoversWaves (response κ) (closure gravitons) ∧
      PremiseLinks.EnergyFloor (SpinTwoSpectrum.energies (closure gravitons)) 0 := by
  refine ⟨regular κ,?_,PhysicalSpinTwo.floor⟩
  simpa only [CoversWaves,closure_closure] using covers hκ

/-- The packet spectrum computed directly from the metric equation
contains exactly the closed joint support of the two helicities. -/
theorem spectrum (hκ : κ ≠ 0) :
    WeakFieldPackets.spectrum (response κ) = closure gravitons := by
  have hs : SpinTwoSpectrum.Stable 1 (-1) 1 (-1) 1 :=
    (SpinTwoSpectrum.stable_iff einstein_passes.1).mpr
      ⟨one_ne_zero,Reciprocity.einstein_reciprocal⟩
  have hv : SpinTwoSpectrum.Covariant (closure gravitons) := by
    rw [← PhysicalSpinTwo.light_only einstein_passes.1 hs]
    exact PhysicalSpinTwo.covariant einstein_passes.1
  have hc := conserves (response κ)
  have hm := (regular κ).coverage.mp (physical hκ).2.1
  have hn := SpinTwoSpectrum.nonzero hc hm hv PhysicalSpinTwo.floor
  have hr := SpinTwoSpectrum.reciprocal hc hm hv PhysicalSpinTwo.floor
  rw [WeakFieldPackets.spectrum_eq (regular κ)]
  exact PhysicalSpinTwo.light_only hc ((SpinTwoSpectrum.stable_iff hc).mpr ⟨hn,hr⟩)
end
end Theory.MetricResponse
