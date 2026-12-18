import math.SymplecticFlow
import math.StoneVonNeumann

/-!
# Quadratic Hamiltonians on a real phase space

A scalar kinetic term and a time-dependent symmetric potential
generate a canonical flow on displacement and frequency. The scale
can absorb the Fourier convention for momentum.
-/

namespace Theory.QuadraticMotion
noncomputable section
open Weyl Weyl.Model
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K : ℝ → X →ₗ[ℝ] X} (r : ℝ)

def hamiltonian (A : X →ₗ[ℝ] X) : Points X →L[ℝ] Points X :=
  LinearMap.toContinuousLinearMap {
    toFun z := point (r⁻¹ • z.snd) (-(r • A z.fst))
    map_add' := by
      intro z w
      apply WithLp.ofLp_injective 2
      simp [point,smul_add,add_comm]
    map_smul' := by
      intro c z
      apply WithLp.ofLp_injective 2
      simp [point,smul_comm r c,smul_comm r⁻¹ c] }

theorem hamiltonian_continuous (h : ∀ x, Continuous (fun t => K t x)) :
    Continuous (fun t => hamiltonian r (K t)) := by
  apply continuous_clm_apply.mpr
  intro z
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    (continuous_const.prodMk (continuous_const.smul (h z.fst)).neg)

theorem hamiltonian_form {A : X →ₗ[ℝ] X} (hs : A.IsSymmetric) :
    Infinitesimal (canonical X) (hamiltonian r A) := by
  intro z w
  rw [form,form]
  change ⟪-(r • A z.fst),w.fst⟫_ℝ - ⟪r⁻¹ • z.snd,w.snd⟫_ℝ +
    (⟪z.snd,r⁻¹ • w.snd⟫_ℝ - ⟪z.fst,-(r • A w.fst)⟫_ℝ) = 0
  rw [inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,hs z.fst w.fst]
  ring

variable [Nontrivial X] (h : ∀ x, Continuous (fun t => K t x))

def motion : Motion (Points X) := Weyl.flow (hamiltonian_continuous r h)

theorem canonical_motion (hs : ∀ t, (K t).IsSymmetric) :
    Canonical (canonical X) (motion r h) :=
  canonical_flow (hamiltonian_continuous r h) (fun t => hamiltonian_form r (hs t))

theorem phase_rate (s t) (z : Points X) :
    HasDerivAt (fun u => motion r h s u z)
      (hamiltonian r (K t) (motion r h s t z)) t :=
  flow_rate (hamiltonian_continuous r h) s t z

theorem phase_start (s) (z : Points X) : motion r h s s z = z :=
  flow_start (hamiltonian_continuous r h) s z

theorem position_rate (s t) (z : Points X) :
    HasDerivAt (fun u => (motion r h s u z).fst) (r⁻¹ • (motion r h s t z).snd) t :=
  (WithLp.fstL 2 ℝ (X) (X)).hasFDerivAt.comp_hasDerivAt t (phase_rate r h s t z)

theorem momentum_rate (s t) (z : Points X) :
    HasDerivAt (fun u => (motion r h s u z).snd)
      (-(r • K t (motion r h s t z).fst)) t :=
  (WithLp.sndL 2 ℝ (X) (X)).hasFDerivAt.comp_hasDerivAt t (phase_rate r h s t z)

theorem velocity_rate (hr : r ≠ 0) (s t) (z : Points X) :
    HasDerivAt (fun u => r⁻¹ • (motion r h s u z).snd)
      (-(K t (motion r h s t z).fst)) t := by
  simpa only [smul_neg,inv_smul_smul₀ hr] using!
    (momentum_rate r h s t z).const_smul r⁻¹

/-- Every solution of the second-order equation gives this same
phase-space motion with the prescribed momentum scale. -/
theorem second_order (hr : r ≠ 0) {x v : ℝ → X}
    (dx : ∀ u, HasDerivAt x (v u) u)
    (dv : ∀ u, HasDerivAt v (-(K u (x u))) u) (s t : ℝ) :
    motion r h s t (point (x s) (r • v s)) = point (x t) (r • v t) := by
  let a := fun u => point (x u) (r • v u)
  have d (u) : HasDerivAt a (hamiltonian r (K u) (a u)) u := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
    apply (e.hasFDerivAt.comp_hasDerivAt u ((dx u).prodMk ((dv u).const_smul r))).congr_deriv
    change point (v u) (r • -(K u (x u))) =
      point (r⁻¹ • r • v u) (-(r • K u (x u)))
    rw [inv_smul_smul₀ hr,smul_neg]
  exact (Dyson.solution (hamiltonian_continuous r h) d s t).symm

end
end Theory.QuadraticMotion
