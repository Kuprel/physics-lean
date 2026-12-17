import FromAxioms.PhotonField
import FromAxioms.SpinPoincare
import FromAxioms.PhysicalSources

/-!
# Smeared field strengths on a single polynomial domain

Both chiral components use arbitrary spacetime Schwartz tests. The scan
resolves creation and absorption on the null cone and calibrates the
antisymmetric one-particle signal against a causal wave response.
The polynomial representation, covariance, source-free equations and
commutator on every finite-particle vector are then consequences.
-/
namespace FromAxioms
noncomputable section
open MeasureTheory Filter Topology Matrix SpinFrame MaxwellModes
  FieldPolynomials PhotonField SpinPoincare SourceNode
open scoped SchwartzMap

namespace MaxwellReadings

abbrev Test := Bool → Fin 2 → Fin 2 → 𝓢(Four, ℂ)
abbrev Point := MaxwellPackets.Point

def matrixAt (f : Test) (b : Bool) (x : Four) : Mat := of fun i j => f b i j x
def sheet (b : Bool) (x : Point) :=
  if b then PhotonPolarization.spinor x else star (PhotonPolarization.spinor x)

def fourier (f : Test) (b : Bool) (s : ℝ) (p : Point) : Mat :=
  let k := MassiveModes.momentum 0 (SpinorPackets.angle p) p.1
  of fun i j => ∫ x, f b i j x *
    Complex.exp (((s * (k ⬝ᵥ (Gauge.metric *ᵥ x)) : ℝ) : ℂ) * Complex.I)

def amplitude (f : Test) (b : Bool) (s : ℝ) (p : Point) :=
  trace (fourier f b s p * strength (sheet b p))

def occupied (f : Test) (x : Four) : Prop := ∃ b, matrixAt f b x ≠ 0
def separated (f g : Test) : Prop :=
  ∀ x y, occupied f x → occupied g y → 0 < SpinStatistics.interval (x-y)

/-- Fourier symbol of the divergence test on each chirality. Raising
the two spinor indices of the null momentum gives its adjugate. -/
def divergence (f : Test) : Prop :=
  ∀ b s, s = 1 ∨ s = -1 → ∀ᵐ p ∂MaxwellPackets.μ,
    ∃ M : Mat, fourier f b s p = M * (momentum (sheet b p)).adjugate

def spin (g : Lifted) (b : Bool) :=
  if b then mat g.linear else (mat g.linear).map (starRingEnd ℂ)

structure Detector where
  emit : Test →ₗ[ℂ] One
  absorb : Test →ₗ[ℂ] Module.Dual ℂ One
  change : Lifted →* (Test ≃ₗ[ℂ] Test)
  carry : Lifted →* (One ≃ₗ[ℂ] One)

end MaxwellReadings
open MaxwellReadings

structure SourceNode.A19.photonPulses (D : Detector) : Prop where
  emission : ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p
  absorption : ∀ f y, D.absorb f y =
    ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ
  active : ∀ b : Bool, ∃ f g, D.emit f (!b) = 0 ∧ D.absorb g (D.emit f) ≠ 0
  strength : ∀ g f b x, (spin g b)ᵀ * matrixAt (D.change g f) b (event g x) * spin g b =
    matrixAt f b x
  outgoing : ∀ g f, D.emit (D.change g f) = D.carry g (D.emit f)
  incoming : ∀ g f v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v
  wave : ∀ f g, ∃ r : ℕ → Four × Four → ℂ,
    (∀ n p, r n p ≠ 0 → occupied f p.1 ∧ occupied g p.2 ∧
      SpinStatistics.interval (p.1-p.2) ≤ 0) ∧
    Tendsto (fun n => ∫ p, r n p) atTop (𝓝 (D.absorb f (D.emit g) - D.absorb g (D.emit f)))

namespace MaxwellReadings
open SymmetricAlgebra
variable {D : Detector} (h : A19.photonPulses D)

def operator (D : Detector) (f : Test) : Operator := field (D.absorb f) (D.emit f)

theorem linear_lower (u v : Module.Dual ℂ One) (a : ℂ) (p : PhotonField.State) :
    lower (a • u + v) p = a • lower u p + lower v p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | ι w => simp [Algebra.smul_def]
  | add p q hp hq => simp only [map_add,hp,hq,smul_add]; abel
  | mul p q hp hq =>
    simp only [Derivation.leibniz,smul_eq_mul,hp,hq,Algebra.smul_def]
    ring

theorem superpose (D : Detector) (a : ℂ) (f g : Test) :
    operator D (a • f + g) = a • operator D f + operator D g := by
  ext p
  simp only [operator,LinearMap.add_apply,LinearMap.smul_apply,apply_field,
    map_add,map_smul,linear_lower,add_mul,smul_mul_assoc,smul_add]
  abel

def strengthField (D : Detector) : Test →ₗ[ℂ] Operator where
  toFun := operator D
  map_add' f g := by simpa using superpose D 1 f g
  map_smul' a f := by
    have zero : operator D 0 = 0 := by
      have e := superpose D 1 0 0
      simpa using e
    simpa [zero] using superpose D a f 0

/-- The same lift acts on polynomials of every degree. -/
def transform (D : Detector) (g : Lifted) : PhotonField.State →ₐ[ℂ] PhotonField.State :=
  SymmetricAlgebra.lift ((ι ℂ One).comp (D.carry g).toLinearMap)

theorem generator (D : Detector) (g : Lifted) (v : One) :
    transform D g (ι ℂ One v) = ι ℂ One (D.carry g v) := by
  rw [transform,lift_ι_apply]; rfl

theorem composition (D : Detector) (g k : Lifted) :
    transform D (g*k) = (transform D g).comp (transform D k) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change transform D (g*k) (ι ℂ One v) = transform D g (transform D k (ι ℂ One v))
  rw [generator,generator,generator,map_mul]
  rfl

theorem identity (D : Detector) : transform D 1 = AlgHom.id ℂ PhotonField.State := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change transform D 1 (ι ℂ One v) = ι ℂ One v
  rw [generator,map_one]
  rfl

include h in
theorem lower_covariant (g : Lifted) (f : Test) (p : PhotonField.State) :
    transform D g (lower (D.absorb f) p) =
      lower (D.absorb (D.change g f)) (transform D g p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c => simp
  | ι w => rw [lower_generator,generator,lower_generator,h.incoming,AlgHom.commutes]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul p q hp hq => simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp,hq]

include h in
theorem covariance (g : Lifted) (f : Test) (p : PhotonField.State) :
    transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p) := by
  change transform D g (operator D f p) = operator D _ _
  rw [operator,operator,apply_field,apply_field,map_add,map_mul,generator,
    lower_covariant h,h.outgoing]

theorem transverse {f : Test} (hf : divergence f) (b : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∀ᵐ p ∂MaxwellPackets.μ, amplitude f b s p = 0 := by
  filter_upwards [hf b s hs] with p hp
  obtain ⟨M,e⟩ := hp
  rw [amplitude,e,mul_assoc,MaxwellModes.maxwell,mul_zero,trace_zero]

include h in
theorem source_free {f : Test} (hf : divergence f) : strengthField D f = 0 := by
  have emit : D.emit f = 0 := by
    funext b
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 MaxwellPackets.μ).symm
    filter_upwards [h.emission f b,transverse hf b 1 (Or.inl rfl)] with p hp he
    simpa using hp.trans he
  have absorb : D.absorb f = 0 := by
    apply LinearMap.ext
    intro y
    rw [h.absorption,LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    apply integral_eq_zero_of_ae
    filter_upwards [transverse hf (!b) (-1) (Or.inr rfl)] with p hp
    simp [hp]
  change operator D f = 0
  have hz : operator D 0 = 0 := map_zero (strengthField D)
  rw [← hz,operator,operator,emit,absorb,map_zero,map_zero]

include h in
theorem locality {f g : Test} (fg : separated f g) :
    Commute (strengthField D f) (strengthField D g) := by
  obtain ⟨r,supp,l⟩ := h.wave f g
  have zero (n p) : r n p = 0 := by
    by_contra ne
    obtain ⟨x,y,ht⟩ := supp n p ne
    exact (fg p.1 p.2 x y).not_ge ht
  have e : D.absorb f (D.emit g) - D.absorb g (D.emit f) = 0 := by
    apply tendsto_nhds_unique l
    simp [zero]
  show strengthField D f * strengthField D g = strengthField D g * strengthField D f
  ext p
  apply sub_eq_zero.mp
  exact (FieldPolynomials.commutator (D.absorb f) (D.absorb g) (D.emit f) (D.emit g) p).trans
    (by rw [e,zero_smul])

include h in
theorem maxwell :
    (∀ g f b x, (spin g b)ᵀ * matrixAt (D.change g f) b (event g x) * spin g b =
      matrixAt f b x) ∧
    (∀ f, divergence f → strengthField D f = 0) ∧
    (∀ g f p, transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p)) ∧
    (∀ f g, separated f g → Commute (strengthField D f) (strengthField D g)) ∧
    (∀ b : Bool, ∃ f g, D.emit f (!b) = 0 ∧
      vacuum (strengthField D g (strengthField D f 1)) ≠ 0) := by
  refine ⟨h.strength,fun _ => source_free h,covariance h,fun _ _ => locality h,fun b => ?_⟩
  obtain ⟨f,g,e,active⟩ := h.active b
  refine ⟨f,g,e,?_⟩
  exact (two_point (D.absorb g) (D.absorb f) (D.emit g) (D.emit f)).trans_ne active

end MaxwellReadings
end
end FromAxioms
