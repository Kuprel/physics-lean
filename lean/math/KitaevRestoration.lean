import math.KitaevTransport

/-!
# Restoration on a full interval of couplings

Adapted from [kitaev-bound v1.1.1](https://github.com/Kuprel/kitaev-bound/tree/d7f364286a9541c6ddc26dc9147a0b54c993e385/Kitaev/Upper).
Source sections in order are `Doublet`, `MatrixElement`, `Site`, `Continuation`, `Restoration`.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli Theory.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Supersymmetry forces one common energy on the two-dimensional block -/

section Scalar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {e y d x : A}

theorem scalar_positive (he : IsStarProjection e) (ne : e ≠ 0)
    (single : ∀ u : A, ∃ z : ℂ, e*u*e = z • e)
    (h : 0 ≤ y) (t : e*y*e = y) : y = ‖y‖ • e := by
  obtain ⟨z,hz⟩ := single y
  rw [t] at hz
  have a := congrArg star hz
  rw [(IsSelfAdjoint.of_nonneg h).star_eq, star_smul,ps he,hz] at a
  have w : star z = z := smul_left_injective ℂ ne a.symm
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp w
  rw [Complex.coe_smul] at hz
  have r0 : 0 ≤ r := by
    apply (smul_le_smul_iff_of_pos_right (lt_of_le_of_ne he.nonneg ne.symm)).mp
    rw [zero_smul,← hz]
    exact h
  rw [hz,norm_smul,norm_proj he ne,mul_one,Real.norm_eq_abs,abs_of_nonneg r0]

theorem odd_zero (h : x*d = -(d*x)) (a : e*d = e) (b : d*e = e) :
    e*x*e = 0 := by
  have v : e*x*e = -(e*x*e) := by
    calc
      _ = e*(x*d)*e := by rw [mul_assoc e (x*d),mul_assoc x,b,mul_assoc]
      _ = _ := by rw [h,mul_neg,neg_mul, ← mul_assoc e d,a]
  have u : (2:ℝ) • (e*x*e) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp v.symm
  exact (smul_eq_zero.mp u).resolve_left (by norm_num)

end Scalar

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Suppression of the matrix element between the two vacua -/

theorem cross (hN : 1 < N) {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N)
    {x : Register N} (h : (system hN).Near (-m:ℤ) (2*m) x) :
    ‖(p N).vac*x*(q N).vac‖ ≤ ‖x‖*(1/2:ℝ)^(m/4) := by
  have u : Commute ((p N).V m m) x := by
    apply Cells.Vcom
    intro i hi hk
    exact (h i (out_after (by omega) (by omega))).1
  have z : (p N).vac * (p N).V m m = (p N).vac :=
    pmL (p N).vP_all ((p N).vP ..) ((p N).vac_le _ _)
  have e : (p N).vac*x*(q N).vac =
      (p N).vac * (x * ((p N).V m m * (q N).vac)) := by
    rw [← mul_assoc x,← u.eq,← mul_assoc,← mul_assoc,z]
  rw [e]
  apply (pn_mul (p N).vP_all _).trans
  have bb : ‖(p N).V m m * (q N).vac‖ ≤ (1/2:ℝ)^(m/4) := by
    change ‖(system hN).p.V m m * (system hN).q.V 0 N‖ ≤ _
    exact (system hN).p_q (i:=m) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left bb (norm_nonneg _))

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### The correction annihilates both product vacua before summing translates -/

section Sectors
variable {A : Type*} [CStarAlgebra A] {H x : A}

variable {N : ℕ} [NeZero N] [PartialOrder A] [StarOrderedRing A]
    {T : Shift N A} {C : Cells T} {u : ℤ → A}

theorem Frame.kill_site (F : Frame C u) {y : A} (c : Commute C.vac y)
    (h : T.S y * C.vac = 0) : y * C.vac = 0 := by
  have a := F.vac_id y
  rw [mul_assoc,h,mul_zero,c.eq,mul_assoc,pm C.vP_all] at a
  exact (smul_eq_zero.mp a.symm).resolve_left (by exact_mod_cast (NeZero.ne N))

end Sectors

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### The continuation argument -/

section Safety
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {p E F : A}

theorem sandwich_smul (hp : IsStarProjection p) (c : ℝ) :
    p*(c • (1:A))*p = c • p := by
  rw [mul_smul_comm,mul_one,smul_mul_assoc,pm hp]

end Safety

end JW

end
end Theory.KitaevStrict

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Return to the periodic Hamiltonian and ground energy -/

theorem make_ground {α E : ℝ} {w : Register N} (nw : w ≠ 0)
    (ps : 0 ≤ hamiltonian N α - E • (1 : Register N))
    (act : hamiltonian N α * w = E • w) : ground N α E := by
  have z : ∃ j, w.col j ≠ 0 := by
    by_contra! h
    apply nw
    ext i j
    exact congrFun (h j) i
  obtain ⟨j,hj⟩ := z
  refine ⟨by rw [Complex.coe_smul]; exact nonneg_iff_posSemidef.mp ps,w.col j,hj,?_⟩
  rw [Complex.coe_smul]
  funext i
  exact congrArg (fun x : Register N => x i j) act

end JW

end
end Theory.KitaevStrict
