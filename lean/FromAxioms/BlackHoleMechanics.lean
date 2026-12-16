import FromAxioms.StationaryCharge

/-!
# The equilibrium Einstein–Maxwell laws

For a connected, regular stationary Killing horizon, use the fixed
background generator t + Ω ψ and the Hamiltonian sign convention
δH_t = δM, δH_ψ = −δJ. The cut can be extremal. Electric charge at infinity
is identified with the flux on the cut by the linearized Maxwell equation.
Variations of area are integrals of the variation of the area element.
The thermal derivation of entropy requires nonzero temperature, with
extension to limiting cold states by continuity.
-/
namespace FromAxioms.BlackHoleMechanics
open HorizonJet HorizonVariation StationaryCharge MeasureTheory Real
noncomputable section
variable {A B C D X Y : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] [AddCommGroup X] [Module ℝ X]
  [MeasurableSpace Y] {μ : Measure Y} {P : Bulk A B C D X} {G : ℝ}

structure Horizon (S : Slice P μ) (G : ℝ) where
  time : X
  axial : X
  Ω : ℝ
  stationary : P.action (time + Ω • axial) P.field = 0
  cut : Y → Variation
  connected : ConnectedSection (fun y => (cut y).p 0)
  einstein : ∀ y, ((cut y).p 0).Electrovac G
  area_finite : Integrable (fun y => (cut y).dA) μ
  flux_finite : Integrable (fun y => (cut y).dQ) μ
  komar : ∀ y, S.horizon (P.dQ (time + Ω • axial)) y = (cut y).dNoether G
  potential : ∀ y, S.horizon (P.ι₃ (time + Ω • axial) (P.theta P.h)) y = (cut y).theta G
  electric : ∀ y, S.horizon P.dFlux y = (cut y).dQ

namespace Horizon
variable {S : Slice P μ} (H : Horizon S G)

def dM := S.hamiltonian H.time
def dJ := -S.hamiltonian H.axial
def dA := ∫ y, (H.cut y).dA ∂μ
def dQ (S : Slice P μ) := S.infinity P.dFlux
def κ (a : Y) := ((H.cut a).p 0).κ
def Φ (a : Y) := ((H.cut a).p 0).φ

theorem zeroth (hg : 0 < G) (a b : Y) : H.κ a = H.κ b ∧ H.Φ a = H.Φ b :=
  HorizonJet.constant hg H.connected H.einstein a b

theorem first (hg : 0 < G) (a : Y) :
    H.dM = H.κ a * H.dA / (8*π*G) + H.Ω * H.dJ + H.Φ a * dQ S := by
  have eq := S.generator H.time H.axial H.Ω H.stationary
  have he (y : Y) : S.horizon (P.boundary (H.time + H.Ω • H.axial)) y =
      H.κ a/(8*π*G) * (H.cut y).dA + H.Φ a * (H.cut y).dQ := by
    change S.horizon (P.dQ _ - P.ι₃ _ _) y = _
    rw [map_sub,Pi.sub_apply,H.komar,H.potential,(H.cut y).boundary hg (H.einstein y)]
    rw [(H.zeroth hg a y).1,(H.zeroth hg a y).2]
    rfl
  simp_rw [he] at eq
  rw [integral_add (H.area_finite.const_mul _) (H.flux_finite.const_mul _),
    integral_const_mul,integral_const_mul] at eq
  rw [dM,dJ,dA,dQ,S.transport P.dFlux P.maxwell,funext H.electric]
  linear_combination eq

theorem heat (hg : 0 < G) (a : Y) {ℏ dS : ℝ} (hh : 0 < ℏ) (hk : H.κ a ≠ 0)
    (thermal : H.dM = ℏ * H.κ a / (2*π) * dS + H.Ω*H.dJ + H.Φ a*dQ S) :
    dS = H.dA / (4*G*ℏ) := by
  have ht : ℏ * H.κ a / (2*π) ≠ 0 := by exact div_ne_zero (mul_ne_zero hh.ne' hk) (by positivity)
  apply mul_left_cancel₀ ht
  calc
    _ = H.κ a * H.dA / (8*π*G) := by linarith [H.first hg a]
    _ = _ := by field_simp; ring

end Horizon

/-- Integrate along any nonzero-temperature family obeying the heat law. -/
theorem entropy {ℏ : ℝ} (A S : ℝ → ℝ)
    (hd : ∀ t, DifferentiableAt ℝ A t)
    (hS : ∀ t, HasDerivAt S (deriv A t / (4*G*ℏ)) t) :
    ∃ C : ℝ, ∀ t, S t = A t / (4*G*ℏ) + C := by
  have h (t : ℝ) : HasDerivAt (fun x => S x - A x / (4*G*ℏ)) 0 t := by
    simpa using! (hS t).sub ((hd t).hasDerivAt.div_const (4*G*ℏ))
  refine ⟨S 0 - A 0 / (4*G*ℏ),fun t => ?_⟩
  have e := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
  linarith


/-- A family of stationary solutions, with the variation at each parameter
value given by its tangent. Neither the entropy nor its derivative is
fixed in advance. -/
theorem equilibrium {ℏ : ℝ} (hg : 0 < G) (hh : 0 < ℏ)
    {P : ℝ → Bulk A B C D X} {slice : ∀ t, Slice (P t) μ}
    (H : ∀ t, Horizon (slice t) G) (a : Y) (area S : ℝ → ℝ)
    (hk : ∀ t, (H t).κ a ≠ 0)
    (ha : ∀ t, HasDerivAt area (H t).dA t)
    (hs : Differentiable ℝ S)
    (thermal : ∀ t, (H t).dM = ℏ * (H t).κ a / (2*π) * deriv S t +
      (H t).Ω * (H t).dJ + (H t).Φ a * Horizon.dQ (slice t)) :
    ∃ c : ℝ, ∀ t, S t = area t / (4*G*ℏ) + c := by
  apply entropy area S (fun t => (ha t).differentiableAt)
  intro t
  rw [(ha t).deriv,← (H t).heat hg a hh (hk t) (thermal t)]
  exact (hs t).hasDerivAt

open Filter Topology in
theorem limiting_entropy {ℏ c a s : ℝ} {area S : ℕ → ℝ}
    (hA : Tendsto area atTop (𝓝 a)) (hS : Tendsto S atTop (𝓝 s))
    (he : ∀ n, S n = area n / (4*G*ℏ) + c) :
    s = a / (4*G*ℏ) + c :=
  tendsto_nhds_unique hS (((hA.div_const _).add_const c).congr'
    (Eventually.of_forall fun n => (he n).symm))


end
end FromAxioms.BlackHoleMechanics
