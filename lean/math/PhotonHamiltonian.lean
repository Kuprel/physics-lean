import math.PhotonPair
import math.OperatorDynamics
import math.AxisSpectrum

/-!
# Gapless Hamiltonians for all inertial observers

The spectrum is the full nonnegative real axis, as a statement about
the complex resolvent of the unbounded generator. Zero is the only
eigenvalue and its eigenspace is the vacuum line.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open TranslationAlgebra SpinFrame WightmanDomain
open scoped InnerProductSpace

abbrev hamiltonian (v : Four) := TranslationCoordinates.H evolution (FutureSpectrum.energy v)

theorem energy_nonzero {v : Four} (hv : FutureSpectrum.Observer v) :
    FutureSpectrum.energy v ≠ 0 := by
  intro e
  have a := FutureSpectrum.eval ![1,0,0,0] v
  rw [e] at a
  simp [FutureSpectrum.spatial] at a
  exact hv.1.ne a

theorem nonnegative {v : Four} (hv : FutureSpectrum.Observer v)
    {x y : space.F} (h : (x,y) ∈ (hamiltonian v).graph) : 0 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨u,a,b⟩ := (hamiltonian v).mem_graph_iff.mp h
  change u.val = x at a
  change hamiltonian v u = y at b
  rw [← a,← b]
  exact positive_energy v hv u

theorem full_energy {v : Four} (hv : FutureSpectrum.Observer v) (z : ℂ) :
    z ∈ EuclideanGap.spectrum (hamiltonian v) ↔ z.im = 0 ∧ 0 ≤ z.re := by
  constructor
  · exact EuclideanGap.nonnegative_spectrum (Stone.self_adjoint _) (nonnegative hv)
  rintro ⟨hi,hr⟩
  let p : Four := ![z.re / v 0,0,0,0]
  have hp : p ∈ FutureSpectrum.cone := by
    refine ⟨div_nonneg hr hv.1.le,?_⟩
    simp [p,Wigner.interval]
    exact sq_nonneg _
  obtain ⟨x,hx⟩ := (joint_spectrum p).mpr hp
  have e : FutureSpectrum.energy v p = z.re := by
    simp [FutureSpectrum.eval,p,FutureSpectrum.spatial,div_mul_cancel₀ _ hv.1.ne']
  have eq : z = (FutureSpectrum.energy v p : ℂ) := by
    rw [e]; exact Complex.ext rfl hi
  rw [eq]
  exact AxisSpectrum.reading evolution _ x hx

theorem stationary (L : Parameter) (c : ℂ) :
    (c • ground,0) ∈ (TranslationCoordinates.H evolution L).graph := by
  rw [TimeGenerators.graph_iff,smul_zero]
  have fix (s : ℝ) : (axis evolution L).U s ground = ground :=
    translation.vacuum (.ofAdd ((-s) • L))
  simp_rw [map_smul,fix]
  exact hasDerivAt_const _ _

theorem eigenstate {L : Parameter} (hL : L ≠ 0) (z : ℂ) {x : space.F} (hx : x ≠ 0) :
    (x,z • x) ∈ (TranslationCoordinates.H evolution L).graph ↔
      z = 0 ∧ x = ⟪ground,x⟫_ℂ • ground := by
  let F := axis evolution L
  constructor
  · intro h
    have im : z.im = 0 := by
      by_contra u
      have a := EuclideanGap.imaginary_estimate (Stone.self_adjoint F) u h
      rw [sub_self,norm_zero,mul_zero] at a
      exact hx (norm_le_zero_iff.mp a)
    have e : z = (z.re : ℂ) := Complex.ext rfl im
    have ray : x = ⟪ground,x⟫_ℂ • ground := by
      rw [e] at h
      exact unique_ray hL x fun n => ⟨_,StoneSupport.eigen_motion F z.re h n⟩
    have g : (x,0) ∈ (Stone.generator F).graph := by
      rw [ray]; exact stationary L _
    have eq := (TimeGenerators.graph_iff F).mp h
    have eq' := (TimeGenerators.graph_iff F).mp g
    have u := eq.unique eq'
    rw [smul_zero,smul_eq_zero] at u
    exact ⟨(smul_eq_zero.mp (u.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))).resolve_right hx,ray⟩
  · rintro ⟨rfl,e⟩
    rw [zero_smul,e]
    exact stationary L _

theorem only_ground {v : Four} (hv : FutureSpectrum.Observer v) (z : ℂ)
    {x : space.F} (hx : x ≠ 0) :
    (x,z • x) ∈ (hamiltonian v).graph ↔ z = 0 ∧ x = ⟪ground,x⟫_ℂ • ground :=
  eigenstate (energy_nonzero hv) z hx

end
end Theory.MaxwellReadings.Radiation
