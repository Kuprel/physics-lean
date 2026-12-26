import CheckEnergy
import math.StoneSupport

/-!
# The physical time generator of a Wilson reconstruction

Use the actual time translation action to construct the unbounded
self-adjoint Hamiltonian. Its resolvent spectrum agrees with the closed
energy set from the joint projection-valued measure. The entire zero
eigenspace is identified without assuming a mass gap.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Use the inverse translation to match U(t) = exp(−itH). The public
characteristic function uses the opposite sign in the exponential. -/
def clockFlow (T : Hierarchy C) : Stone.Flow T.H.carrier where
  U t := by
    let z := WilsonTime.along (-t)
    let A := T.theory.translations
    let L : T.H.carrier →ₗᵢ[ℂ] T.H.carrier := ⟨(A.operator z).toLinearMap,A.unitary z⟩
    apply LinearIsometryEquiv.ofSurjective L
    intro x
    refine ⟨A.operator (-z) x,?_⟩
    change A.operator z (A.operator (-z) x) = x
    rw [← ContinuousLinearMap.comp_apply,A.add,add_neg_cancel,A.identity]
    rfl
  zero x := by
    change T.theory.translations.operator (WilsonTime.along (-0)) x = x
    rw [show WilsonTime.along (-0) = 0 by ext; simp [WilsonTime.along],
      T.theory.translations.identity]
    rfl
  add t u x := by
    let A := T.theory.translations
    change A.operator (WilsonTime.along (-(t+u))) x =
      A.operator (WilsonTime.along (-t)) (A.operator (WilsonTime.along (-u)) x)
    rw [← ContinuousLinearMap.comp_apply,A.add,neg_add]
    congr 2
    exact PiLp.single_add _ _
  strong x := by
    change Continuous fun t => T.theory.translations.operator (WilsonTime.along (-t)) x
    apply (T.theory.translations.stronglyContinuous x).comp (f := fun t : ℝ => WilsonTime.along (-t))
    let z := fun t : ℝ => (WilsonTime.along (-t)).ofLp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (f := z)
    apply continuous_pi
    intro i
    change Continuous fun t : ℝ => (PiLp.single 2 (Fin.last 3) (-t) : Spacetime) i
    simp only [PiLp.single_apply]
    by_cases hi : i = Fin.last 3
    · simp only [ite_eq_left hi]
      exact continuous_id.neg
    · simp only [ite_eq_right hi]
      exact continuous_const

def hamiltonian (T : Hierarchy C) := Stone.generator (clockFlow T)

theorem hamiltonian_self_adjoint (T : Hierarchy C) : IsSelfAdjoint (hamiltonian T) :=
  Stone.self_adjoint (clockFlow T)

theorem represents {T : Hierarchy C} (h : T.Reconstructed) :
    StoneSupport.Represents (clockFlow T) (spectrum T) where
  finite x := by change IsFiniteMeasure (T.theory.energyMomentum.diagonal x); infer_instance
  mass := total T
  matrix x t := by
    change ⟪x,T.theory.translations.operator (WilsonTime.along (-t)) x⟫_ℂ =
      ∫ p, Complex.exp (((-(time p*t) : ℝ) : ℂ) * Complex.I) ∂T.theory.energyMomentum.diagonal x
    rw [← h.axioms.w0.spectralRepresentation]
    unfold charFun
    apply integral_congr_ae
    filter_upwards with p
    simp only [WilsonTime.along,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial]
    change Complex.exp ((((-t) * time p : ℝ) : ℂ) * Complex.I) = _
    rw [neg_mul,mul_comm t]

section
/-- Real spectral parameters where H − e has no bounded inverse into its graph. -/
def operatorEnergies (T : Hierarchy C) : Set ℝ :=
  {e : ℝ | (e : ℂ) ∈ EuclideanGap.spectrum (hamiltonian T)}

variable {T : Hierarchy C}

theorem generator_spectrum (h : T.Reconstructed) : operatorEnergies T = energies T := by
  have e := StoneSupport.spectrum_eq (F := clockFlow T) (P := spectrum T) (represents h)
  unfold operatorEnergies hamiltonian energies energyLaw
  unfold StoneSupport.energySupport at e
  exact e

theorem generator_clauses (h : T.Reconstructed) (tr : T.TraceTest) (lin : TraceLinear T) :
    (0 ∈ operatorEnergies T ∧ operatorEnergies T ⊆ Ici 0 ∧ (∃ e ∈ operatorEnergies T, 0 < e) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (operatorEnergies T) (Ioo 0 Δ)) ↔ CommonTime T := by
  rw [generator_spectrum h]
  exact spectral_clauses h tr lin

theorem vacuum_ground (h : T.Reconstructed) :
    (T.theory.fields.vacuum.val,0) ∈ (hamiltonian T).graph := by
  let Ω := T.theory.fields.vacuum.val
  have e : (fun t => (clockFlow T).U t Ω) = fun _ => Ω := by
    funext t
    change T.theory.translations.operator (WilsonTime.along (-t)) Ω = Ω
    rw [← T.theory.translationCompatibility]
    exact h.axioms.w2.vacuumInvariant _
  have d : DifferentiableAt ℝ (fun t => (clockFlow T).U t Ω) 0 := by
    rw [e]
    exact differentiableAt_const _
  apply (hamiltonian T).mem_graph_iff.mpr
  refine ⟨⟨Ω,d⟩,rfl,?_⟩
  change Complex.I • deriv (fun t => (clockFlow T).U t Ω) 0 = (0 : T.H.carrier)
  rw [e,deriv_const,smul_zero]

end

section
variable {T : Hierarchy C}

theorem time_coefficient (h : T.Reconstructed) (x : T.H.carrier) (t : ℝ) :
    charFun (energyLaw T x) t = ⟪x,(clockFlow T).U (-t) x⟫_ℂ := by
  have m : Measurable time := (spectrum T).measurable
  rw [energyLaw,charFun_apply_real,integral_map m.aemeasurable (by fun_prop),
    (represents h).matrix]
  apply integral_congr_ae
  filter_upwards with p
  change Complex.exp ((t : ℂ) * time p * Complex.I) =
    Complex.exp (((-(time p * -t) : ℝ) : ℂ) * Complex.I)
  rw [mul_neg,neg_neg,Complex.ofReal_mul,mul_comm (t : ℂ)]

theorem unique_ground (h : T.Reconstructed) (x : T.H.carrier)
    (ground : (x,0) ∈ (hamiltonian T).graph) :
    ∃ c : ℂ, c • T.theory.fields.vacuum.val = x := by
  obtain ⟨v,vx,vy⟩ := (hamiltonian T).mem_graph_iff.mp ground
  change v.val = x at vx
  change Stone.generator (clockFlow T) v = 0 at vy
  have k (t : ℝ) : (clockFlow T).U t x = x := by
    have b := StoneSupport.rotate_bound (clockFlow T) 0 v t
    rw [vy,vx] at b
    simpa [StoneSupport.rotate,sub_eq_zero] using b
  let μ := energyLaw T x
  have : IsFiniteMeasure μ := by unfold μ energyLaw; infer_instance
  let z := fun _ : ℝ => (0 : ℝ)
  have zm : Measurable z := measurable_const
  have eq : μ = μ.map z := by
    apply Measure.ext_of_charFun
    funext t
    rw [show charFun μ t = charFun μ 0 by rw [time_coefficient h,k,time_coefficient h,k],
      charFun_apply_real,charFun_apply_real,integral_map zm.aemeasurable (by fun_prop)]
    simp [z]
  have zero : μ (Ioi 0) = 0 := by
    rw [eq,Measure.map_apply zm measurableSet_Ioi]
    simp [z]
  apply vacuum_only T h x
  simpa only [μ,energyLaw,Measure.map_apply (show Measurable time from (spectrum T).measurable)
    measurableSet_Ioi] using zero

end

section
/-- A state orthogonal to the vacuum, without a claim about its energy distribution. -/
def Excited (T : Hierarchy C) : Prop :=
  ∃ v : T.H.carrier, v ≠ 0 ∧ ⟪T.theory.fields.vacuum.val,v⟫_ℂ = 0

variable {T : Hierarchy C}

theorem positive_iff_excited (h : T.Reconstructed) :
    (∃ a ∈ energies T, 0 < a) ↔ Excited T := by
  constructor
  · rintro ⟨a,ha,pa⟩
    obtain ⟨b,hb,near⟩ := Metric.mem_closure_iff.mp ha a pa
    have pos : 0 < b := by
      rw [Real.dist_eq] at near
      linarith only [(abs_lt.mp near).2]
    obtain ⟨x,hx⟩ := mem_iUnion.mp hb
    have p := (Measure.mem_support_iff_forall b).mp hx (Ioc 0 (b+1))
      (Ioc_mem_nhds pos (by linarith))
    rw [energyLaw,Measure.map_apply (show Measurable time from (spectrum T).measurable)
      measurableSet_Ioc] at p
    refine ⟨centered T x,?_,centered_orth h x⟩
    intro z
    have q := congrArg ((spectrum T).cut (b+1)) z
    rw [centered,map_sub,map_smul,vacuum_cut h,smul_zero,sub_zero,map_zero] at q
    apply p.ne'
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    change ((spectrum T).diag x).real ((spectrum T).low (b+1)) = 0
    rw [(spectrum T).diagonal,q,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · rintro ⟨x,nx,ox⟩
    obtain ⟨a,pa,ha⟩ := positive_energy T h x nx ox
    exact ⟨a,support_subset T x ha,pa⟩

/-- Exact version for a reconstruction without linearity of the Euclidean
trace insertion. It keeps the nontriviality requirement separate. -/
theorem operator_criterion (h : T.Reconstructed) :
    (0 ∈ operatorEnergies T ∧ operatorEnergies T ⊆ Ici 0 ∧ (∃ e ∈ operatorEnergies T, 0 < e) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ Disjoint (operatorEnergies T) (Ioo 0 Δ)) ↔ Excited T ∧ CommonTime T := by
  rw [generator_spectrum h,positive_iff_excited h,energies_gap,local_criterion h]
  exact ⟨fun v => v.2.2,fun v => ⟨vacuum_energy h,energy_nonneg h,v⟩⟩

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.generator_spectrum
#print axioms WilsonPublicCheck.unique_ground
#print axioms WilsonPublicCheck.operator_criterion
#print axioms WilsonPublicCheck.generator_clauses
