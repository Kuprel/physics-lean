import math.QuadraticTransport
import math.QuadraticCovariance

/-!
# Scattering for compact bilocal sources

The operator between the remote past and future stabilizes exactly
as soon as the interval covers the support. The functional is its
vacuum matrix element, computed separately in each Hilbert space.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open SingletFamilies Filter Topology Set
open PacketFamily (Act Stationary)
open CompactDrive (covered Covers)
open scoped InnerProductSpace Interval

variable {H I K E Λ : Type} [Fintype Λ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {t : ℂ} {x : I → H} {α : Act I} {f : Prep I → K} {g : Prep I → E}
  (m : Model t x f) (n : Model t x g)

theorem Model.still (J : Path x Λ) {s u : ℝ}
    (a : ∀ r ∈ [[s,u]], ∀ p, insertions (J.legs r) (J.amplitude r) t x f p = 0) (y : K) :
    m.propagator J s u y = y := by
  apply sub_eq_zero.mp
  apply m.total
  intro p
  rw [← inner_conj_symm,inner_sub_left]
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := u) (f := fun r => ⟪m.propagator J s r y,f p⟫_ℂ)
    (f' := fun _ => 0) (fun r e => by
      simpa only [a r e p,inner_zero_right,mul_zero] using m.trace J s y p r)
    (intervalIntegrable_const)
  have q : m.propagator J s s y = y := (m.system J).initial _ _
  rw [intervalIntegral.integral_zero,q] at d
  rw [← d,map_zero]

variable [CompleteSpace H] (h : Stationary α x) (J : Pulse I)

theorem Model.stabilizes {R S : ℝ} (c : Covers J.profile R) (l : R ≤ S) (y : K) :
    m.propagator (J.path h) (-S) S y = m.propagator (J.path h) (-R) R y := by
  have a : m.propagator (J.path h) (-S) (-R) y = y := by
    apply m.still
    rw [uIcc_of_le (neg_le_neg l)]
    exact fun r e => J.off h c ((le_neg.mp e.2).trans (neg_le_abs _))
  have b (w : K) : m.propagator (J.path h) R S w = w := by
    apply m.still
    rw [uIcc_of_le l]
    exact fun r e => J.off h c (e.1.trans (le_abs_self _))
  rw [← m.cocycle _ (-S) (-R),a,← m.cocycle _ (-R) R,b]

def Model.scatter : K ≃ₗᵢ[ℂ] K :=
  let R := (covered J.profile).choose
  m.propagator (J.path h) (-R) R

theorem Model.at_radius {R : ℝ} (c : Covers J.profile R) (y : K) :
    m.scatter h J y = m.propagator (J.path h) (-R) R y := by
  have q := (covered J.profile).choose_spec.2
  rcases le_total (covered J.profile).choose R with e|e
  · exact (m.stabilizes h J q e y).symm
  exact m.stabilizes h J c e y

theorem Model.remote (y : K) :
    Tendsto (fun R : ℝ => m.propagator (J.path h) (-R) R y) atTop (𝓝 (m.scatter h J y)) := by
  obtain ⟨R,_,a⟩ := covered J.profile
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono
    fun _ b => m.at_radius h J (fun r e => a r (b.trans e)) y)

def Model.response : ℂ := ⟪f vac,m.scatter h J (f vac)⟫_ℂ

theorem Model.normalized (a : ⟪f vac,f vac⟫_ℂ = 1) (z : J.profile.val = 0) :
    m.response h J = 1 := by
  have c : Covers J.profile 0 := fun r _ => congrFun z r
  have q : m.propagator (J.path h) 0 0 (f vac) = f vac := (m.system _).initial _ _
  rw [Model.response,m.at_radius h J c,neg_zero,q,a]

theorem Model.scattering {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p) (y : K) :
    T (m.scatter h J y) = n.scatter h J (T y) :=
  m.transport n _ e _ _ _

theorem Model.same_response {T : K ≃ₗᵢ[ℂ] E} (e : ∀ p, T (f p) = g p) :
    m.response h J = n.response h J := by
  rw [Model.response,Model.response,← T.inner_map_map,m.scattering n h J e,e]

end
end Theory.QuadraticWords
