import FromAxioms.GaussianReadings
import FromAxioms.ObserverReadings
import FromAxioms.BisognanoWichmann

/-!
# From scalar packet intensities to the thermal wedge algebra

A detector measures compact frequency packets. Invariance of those real
readings determines a measure. Repeatability of filtered energies puts
its support in the forward cone. The construction then supplies a Hilbert
space and Weyl operators for the entire wedge test space.
-/
namespace FromAxioms
noncomputable section
open WedgeWave WedgeTest WedgeDecay WedgeBoost WedgeCorrelation WeylVacuum
  MeasureTheory SourceNode
open scoped Real ComplexConjugate ComplexOrder

/-- Equal intensity for each boosted pulse and each transverse half turn.
The gain of the detector is the same in these tests. -/
structure SourceNode.A19.scalarPackets (μ : Measure X) (read : (X → ℝ) → ℝ) : Prop where
  budget : ∃ n : ℕ, Integrable (weight n) μ
  intensity : ∀ f, Continuous f → HasCompactSupport f → read f = ∫ p, (f p)^2 ∂μ
  boosted : ∀ s f, Continuous f → HasCompactSupport f → read (f ∘ boost s) = read f
  turned : ∀ f, Continuous f → HasCompactSupport f → read (f ∘ transverse) = read f

namespace WedgeReadings
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {read : (X → ℝ) → ℝ}

theorem measure_eq (test : A19.scalarPackets μ read) (b : X ≃ₜ X)
    (same : ∀ f, Continuous f → HasCompactSupport f → read (f ∘ b) = read f) :
    Measure.map b μ = μ := by
  have : (Measure.map b μ).Regular := Measure.Regular.map (μ := μ) b
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro g
  let f := (fun r : NNReal => Real.sqrt (r : ℝ)) ∘ g
  have c : Continuous f := by unfold f; fun_prop
  have k : HasCompactSupport f := g.hasCompactSupport.comp_left (by simp)
  have h := same f c k
  rw [test.intensity _ (c.comp b.continuous) (k.comp_homeomorph b),test.intensity f c k] at h
  rw [integral_map b.continuous.measurable.aemeasurable (by fun_prop)]
  simpa only [f,Function.comp_apply,Real.sq_sqrt (NNReal.coe_nonneg _)] using h

def turn : X ≃ₜ X where
  toFun := transverse
  invFun := transverse
  left_inv := by intro p; simp [transverse]
  right_inv := by intro p; simp [transverse]
  continuous_toFun := by unfold transverse; fun_prop
  continuous_invFun := by unfold transverse; fun_prop

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ} {prep : ℝ → ℕ → ℝ → Prop}

def spectrum (test : A19.scalarPackets μ read) (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverReadings.windows μ) prep) : Spectrum where
  μ := μ
  forward := (ObserverReadings.support a22 copies).mono fun _ hp => ⟨hp.1,hp.2.1⟩
  tempered := test.budget
  invariant r := measure_eq test (changeFrame r) (test.boosted r)
  rotation := measure_eq test turn test.turned

variable (S : Spectrum)

def covariance : Test →+ Test →+ ℂ where
  toFun f := {
    toFun := cov S f
    map_zero' := by simp [cov,packet]
    map_add' := fun g h => sum_right S g h f }
  map_zero' := by
    apply AddMonoidHom.ext
    intro g
    simp [cov,packet]
  map_add' f g := by
    apply AddMonoidHom.ext
    intro h
    exact sum_left S f g h

/-- A finite quadratic form in the two-point readings is an integral of
positive rank-one forms. The interchange only uses pair integrability. -/
theorem positive : (Matrix.of fun f g => covariance S f g).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext (fun i j => (hermitian S j i).symm),fun x => ?_⟩
  let q := fun i j p => star (x i) * (conj (packet i p 0) * packet j p 0) * x j
  have hi (i j) : Integrable (q i j) S.μ :=
    ((finite_pair S i j).const_mul _).mul_const _
  have h : 0 ≤ ∫ p, ∑ i ∈ x.support, ∑ j ∈ x.support, q i j p ∂S.μ := by
    letI : OrderClosedTopology ℂ := Complex.orderClosedTopology
    apply integral_nonneg
    intro p
    exact (GaussianReadings.rank_one (fun f : Test => packet f p 0)).2 x
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at h
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)] at h
  simp only [q,integral_mul_const,integral_const_mul] at h
  exact h

structure Realized (S : Spectrum) where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  state : Vacuum S E

attribute [instance] Realized.norm Realized.space Realized.complete

theorem scalar_wedge_vacuum (test : A19.scalarPackets μ read) (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverReadings.windows μ) prep) :
    ∃ P : Spectrum, P.μ = μ ∧ Nonempty (Realized P) := by
  let P := spectrum test a22 copies
  obtain ⟨v⟩ := GaussianReadings.reconstruct (covariance P) (positive P)
  exact ⟨P,rfl,⟨{ E := v.E, state := ⟨v.Ω,v.W,v.unit,v.adj,v.law,v.gaussian,v.total⟩ }⟩⟩

theorem temperature (test : A19.scalarPackets μ read) (a22 : A22 s)
    (copies : A22.repeatable s vac (ObserverReadings.windows μ) prep)
    {c a ℏ k : ℝ} (hc : 0 < c) (ha : 0 < a) (hh : 0 < ℏ) (hk : 0 < k) :
    ∃ P : Spectrum, P.μ = μ ∧ ∃ V : Realized P,
    let T := ℏ*a/(2*π*c*k)
    0 < T ∧ BisognanoWichmann.Thermal V.state c a (ℏ/(k*T)) := by
  obtain ⟨P,h,⟨V⟩⟩ := scalar_wedge_vacuum test a22 copies
  exact ⟨P,h,V,BisognanoWichmann.temperature V.state hc ha hh hk⟩

end WedgeReadings
end
end FromAxioms
