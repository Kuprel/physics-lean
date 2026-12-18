import math.PhotonExcitation
import math.SpectralBounds
import physics.Axioms
import physics.ElectromagneticAxioms

namespace Theory
noncomputable section
open MeasureTheory Filter Topology Matrix SpinFrame MaxwellModes
  FieldPolynomials PhotonField SpinPoincare Axioms
open scoped SchwartzMap

open MaxwellReadings

namespace MaxwellReadings
open SymmetricAlgebra
variable {D : Detector} (h : PhotonReadings D)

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
  obtain ⟨f,g,e,active⟩ := detectable D h.emission h.absorption b
  refine ⟨f,g,e,?_⟩
  exact (two_point (D.absorb g) (D.absorb f) (D.emit g) (D.emit f)).trans_ne active
end MaxwellReadings
end
end Theory
