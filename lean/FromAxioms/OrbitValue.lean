import FromAxioms.DensityControl
import FromAxioms.OrbitContinuity

/-!
# Evaluating regular packet densities at a specified momentum

Pass between shell null sets and Haar null sets. Continuity on the
spinor group removes the almost-everywhere ambiguity. The value on a
right coset is constant, so the construction is independent of the frame.
-/

namespace FromAxioms.OrbitValue
open MeasureTheory Filter SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity ShellPackets ShellMeasure NullOrbit
open RegularPacket DensityControl
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} (O : Orbit h)

omit [CompleteSpace H] in
theorem frames : ∃ k : Shell O.mass, Nonempty (Section k) := by
  generalize e : O.mass = t
  have a := O.nonneg
  rw [e] at a
  rcases a.eq_or_lt with rfl | pos
  · exact ⟨lightRay,⟨lightFrames⟩⟩
  · exact ⟨rest pos,⟨restFrames pos⟩⟩

omit [CompleteSpace H] in
theorem shell_properties :
    SFinite O.measure ∧ NeZero O.measure ∧
      ∀ A : Spinor, MeasurePreserving (fun p => A • p) O.measure O.measure := by
  have e := O.standard
  generalize O.measure = ν at e ⊢
  generalize O.mass = t at ν
  have aux {m : ℝ} {μ : Measure (Shell m)} (r : Region μ) : NeZero μ := by
    obtain ⟨s,_,pos,_⟩ := r
    exact ⟨fun z => by simp [z] at pos⟩
  rcases e with ⟨pos,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨inferInstance,aux (rest_region pos),massive_invariant pos⟩
  · exact ⟨inferInstance,aux light_region,light_invariant⟩

omit [CompleteSpace H] in
theorem null {k : Shell O.mass} (L : Section k) {s : Set Four} (hs : MeasurableSet s) :
    O.ρ s = 0 ↔ misses s k.momentum := by
  obtain ⟨sf,nz,inv⟩ := shell_properties O
  rw [Orbit.ρ,base,Measure.map_apply BorelFrames.continuous_momentum.measurable hs]
  constructor
  · intro n
    have u : ∀ᵐ p ∂O.measure, p.momentum ∉ s := by
      simpa only [ae_iff,not_not,Set.preimage] using n
    obtain ⟨p,hp⟩ := ((swap_shell (μ := O.measure) hs).mp
      (ae_of_all _ fun A => (inv A⁻¹).quasiMeasurePreserving.ae u)).exists
    exact NullOrbit.transitive L p k hp
  · intro n
    obtain ⟨A,hA⟩ := ((swap_shell (μ := O.measure) hs).mpr
      (ae_of_all _ fun p => NullOrbit.transitive L k p n)).exists
    have e := (inv A).quasiMeasurePreserving.ae hA
    simpa only [ae_iff,inv_smul_smul,not_not,Set.preimage] using e

omit [CompleteSpace H] in
theorem pull {k : Shell O.mass} (L : Section k) {Q : Four → Prop}
    (mq : MeasurableSet {p | Q p}) : (∀ᵐ p ∂O.ρ, Q p) ↔
      ∀ᵐ g ∂haar, Q (g • k).momentum := by
  have e := null O L mq.compl
  rw [ae_iff]
  refine e.trans ?_
  constructor
  · intro h
    filter_upwards [(quasiMeasurePreserving_inv haar).ae h] with g hg
    simpa [move_apply,SpinOrbit.momentum] using hg
  · intro h
    filter_upwards [(quasiMeasurePreserving_inv haar).ae h] with g hg
    simpa [move_apply,SpinOrbit.momentum] using hg

variable {k : Shell O.mass} (L : Section k)

include L in
theorem exists_value {x : H} (r : Regular O x) :
    ∃ u : Spinor → ℝ, Continuous u ∧ u =ᵐ[haar] fun g => value O x (g • k).momentum := by
  have m := DensityControl.measurable O x
  have c : Continuous (fun g : Spinor => (g • k).momentum) :=
    BorelFrames.continuous_momentum.comp (continuous_id.smul continuous_const)
  apply OrbitContinuity.version (m.comp c.measurable)
  intro ε he
  filter_upwards [regular_estimate O r ε he] with A hA
  have me := measurableSet_lt ((m.comp (move A).continuous.measurable).dist m)
    (measurable_const (a := ε))
  filter_upwards [(pull O L me).mp hA] with g hg
  simp only [Function.comp_apply,mul_smul]
  exact hg

def profile {x : H} (r : Regular O x) := (exists_value O L r).choose

theorem continuous_profile {x : H} (r : Regular O x) :
    Continuous (profile O L r) := (exists_value O L r).choose_spec.1

theorem profile_ae {x : H} (r : Regular O x) :
    profile O L r =ᵐ[haar] fun g => value O x (g • k).momentum := (exists_value O L r).choose_spec.2

theorem independent {x : H} (r : Regular O x) (g a : Spinor) (e : g • k = a • k) :
    profile O L r g = profile O L r a := by
  let b := g⁻¹*a
  have fixed : b • k = k := by rw [show b = _ from rfl,mul_smul,← e,inv_smul_smul]
  have eq : (fun z => profile O L r (z*b)) = profile O L r := by
    apply (Continuous.ae_eq_iff_eq haar
      ((continuous_profile O L r).comp (continuous_id.mul continuous_const))
      (continuous_profile O L r)).mp
    filter_upwards [(quasiMeasurePreserving_mul_right haar b).ae (profile_ae O L r),
      profile_ae O L r] with z u v
    change profile O L r (z*b) = profile O L r z
    rw [u,v,mul_smul,fixed]
  simpa only [b,mul_inv_cancel_left] using (congrFun eq g).symm

end
end FromAxioms.OrbitValue
