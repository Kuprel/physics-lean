import math.FieldTransport
import math.PhotonExcitation

/-!
# Maxwell operators on finite-particle vectors

The transport law can be checked on the vacuum and degree one. The
divergence and support tests each use only the Fourier data of the
specified test functions. No calibration of other tests is needed.
-/
namespace Theory.MaxwellReadings
noncomputable section
open MeasureTheory Filter Topology Matrix SpinFrame MaxwellModes
  FieldPolynomials PhotonField SpinPoincare
open scoped SchwartzMap

variable {D : Detector} {g : Lifted} {f k : Test}

theorem lower_covariant (incoming : ∀ v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v)
    (p : PhotonField.State) :
    transform D g (lower (D.absorb f) p) =
      lower (D.absorb (D.change g f)) (transform D g p) :=
  FieldPolynomials.lower_covariant (T := (D.carry g).toLinearMap)
    (a := D.absorb f) (b := D.absorb (D.change g f)) incoming p

/-- Covariance of the entire polynomial field is equivalent to two
one-particle identities, even when no scalar amplitude is specified. -/
theorem covariance_iff :
    (∀ p, transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p)) ↔
    D.emit (D.change g f) = D.carry g (D.emit f) ∧
    ∀ v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v := by
  conv_rhs => lhs; rw [eq_comm]
  exact transport_iff (T := (D.carry g).toLinearMap) (a := D.absorb f)
    (b := D.absorb (D.change g f)) (v := D.emit f) (w := D.emit (D.change g f))

theorem covariance (outgoing : D.emit (D.change g f) = D.carry g (D.emit f))
    (incoming : ∀ v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v)
    (p : PhotonField.State) :
    transform D g (strengthField D f p) =
      strengthField D (D.change g f) (transform D g p) :=
  covariance_iff.mpr ⟨outgoing,incoming⟩ p

theorem source_free (emission : ∀ b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p)
    (absorption : ∀ y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ)
    (hf : divergence f) : strengthField D f = 0 := by
  have emit : D.emit f = 0 := by
    funext b
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 MaxwellPackets.μ).symm
    filter_upwards [emission b,transverse hf b 1 (Or.inl rfl)] with p hp he
    simpa using hp.trans he
  have absorb : D.absorb f = 0 := by
    apply LinearMap.ext
    intro y
    rw [absorption,LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    apply integral_eq_zero_of_ae
    filter_upwards [transverse hf (!b) (-1) (Or.inr rfl)] with p hp
    simp [hp]
  change operator D f = 0
  have hz : operator D 0 = 0 := map_zero (strengthField D)
  rw [← hz,operator,operator,emit,absorb,map_zero,map_zero]

theorem commute_iff :
    Commute (strengthField D f) (strengthField D k) ↔
      D.absorb f (D.emit k) = D.absorb k (D.emit f) :=
  commute_iff_pairing (D.absorb f) (D.absorb k) (D.emit f) (D.emit k)

/-- An almost-everywhere support bound suffices. The approximating
integrals vanish for separated tests, as does their limit. -/
theorem locality {r : ℕ → Four × Four → ℂ}
    (supp : ∀ n, ∀ᵐ p, r n p ≠ 0 → occupied f p.1 ∧ occupied k p.2 ∧
      SpinStatistics.interval (p.1-p.2) ≤ 0)
    (limit : Tendsto (fun n => ∫ p, r n p) atTop
      (𝓝 (D.absorb f (D.emit k) - D.absorb k (D.emit f))))
    (sep : separated f k) : Commute (strengthField D f) (strengthField D k) := by
  apply commute_iff.mpr
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique limit
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [supp n] with p hp
  by_contra ne
  obtain ⟨x,y,ht⟩ := hp ne
  exact (sep p.1 p.2 x y).not_ge ht

theorem active_helicity (D : Detector)
    (emission : ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p)
    (absorption : ∀ f y, D.absorb f y =
      ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ)
    (b : Bool) : ∃ f k, D.emit f (!b) = 0 ∧
      vacuum (strengthField D k (strengthField D f 1)) ≠ 0 := by
  obtain ⟨f,k,e,active⟩ := detectable D emission absorption b
  refine ⟨f,k,e,?_⟩
  exact (two_point (D.absorb k) (D.absorb f) (D.emit k) (D.emit f)).trans_ne active

end
end Theory.MaxwellReadings
