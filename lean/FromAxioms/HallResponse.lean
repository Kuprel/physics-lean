import FromAxioms.HallAlgebra

/-!
# Hall response and the occupied-projector curvature

Momenta have period one. The cell integral of the transverse response
divided by 2π is the conductance in units of e²/h. We orient the cell
by the ordered pair (ex, ey) and drive in the second direction.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}
open MeasureTheory

def d {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (F : Point → A) (v p : Point) := fderiv ℝ F p v

def curvature (P : Point → M n) (p : Point) :=
  trace (P p * bracket (d P ex p) (d P ey p))

def cellIntegral (f : Point → ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f (x,y)

def chern (P : Point → M n) := (cellIntegral (curvature P)).im / (2 * π)

def correction (H P : Point → M n) (p : Point) := solve (H p) (P p) (d P ey p)

def j (H P : Point → M n) (p : Point) := trace (correction H P p * d H ex p)

def conductance (H P : Point → M n) :=
  (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (j H P (x,y)).re) / (2 * π)

def Lattice (P : Point → M n) :=
  (∀ t : ℝ, P (1,t) = P (0,t)) ∧ (∀ t : ℝ, P (t,1) = P (t,0))

/-- A continuous selection of whole eigenspaces. The separation condition
excludes a degeneracy shared with the complement. -/
structure Insulator (H P : Point → M n) : Prop where
  regular : ContDiff ℝ 2 H
  occupied : Continuous P
  hermitian : ∀ p, IsSelfAdjoint (H p)
  orthogonal : ∀ p, IsSelfAdjoint (P p)
  isolated : ∀ p, Band (H p) (P p)
  period : Lattice H
  seams : Lattice P

theorem line_rate {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : Point → A} (h : Differentiable ℝ F) (v p : Point) :
    HasDerivAt (fun t : ℝ => F (p + t • v)) (d F v p) 0 := by
  have hv : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  simpa only [zero_smul,add_zero] using!
    ((h _).hasFDerivAt.comp_hasDerivAt 0 hv)

theorem cont_curvature {P : Point → M n} (h : ContDiff ℝ 2 P) :
    Continuous (curvature P) := by
  have hd (v) : Continuous (d P v) :=
    (h.continuous_fderiv (by decide)).clm_apply continuous_const
  exact (trCL n).continuous.comp (h.continuous.mul (((hd ex).mul (hd ey)).sub ((hd ey).mul (hd ex))))

namespace Insulator
variable {H P : Point → M n} (h : Insulator H P)
include h

theorem proj_reg : ContDiff ℝ 2 P := Adiabatic.smooth h.regular h.occupied h.isolated

theorem tangent (p v : Point) : D (P p) (d P v p) = 0 := by
  have hd := line_rate (h.proj_reg.differentiable (by decide)) v p
  have he := hd.mul hd
  have heq := he.unique (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (h.isolated (p + t • v)).idem))
  simp only [zero_smul,add_zero] at heq
  rw [D_apply,add_comm,heq,sub_self]

theorem differentiated (p v : Point) :
    bracket (d H v p) (P p) = bracket (d P v p) (H p) := by
  have dh := line_rate (h.regular.differentiable (by decide)) v p
  have dp := line_rate (h.proj_reg.differentiable (by decide)) v p
  have he := (dh.mul dp).unique ((dp.mul dh).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (h.isolated (p + t • v)).comm))
  simp only [zero_smul,add_zero] at he
  unfold bracket
  rw [sub_eq_sub_iff_add_eq_add]
  exact he

theorem correction_eq (p : Point) : Response (H p) (P p) (d P ey p) (correction H P p) :=
  solve_eq (h.isolated p) (h.tangent p ey)

theorem kubo (p : Point) : j H P p = -Complex.I * curvature P p :=
  response_trace (h.isolated p) (h.correction_eq p) (h.differentiated p ex)
end Insulator


theorem im_cell {f : Point → ℂ} (hc : Continuous f) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, (f (x,y)).im) = (cellIntegral f).im := by
  have hi (x : ℝ) : IntervalIntegrable (fun y => f (x,y)) volume 0 1 :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have ho : Continuous (fun x => ∫ y in (0:ℝ)..1, f (x,y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => f (x,y)) hc _ _
  change (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, Complex.imCLM (f (x,y))) = _
  simp_rw [fun x => Complex.imCLM.intervalIntegral_comp_comm (hi x)]
  exact Complex.imCLM.intervalIntegral_comp_comm (ho.intervalIntegrable _ _)

namespace Insulator
variable {H P : Point → M n} (h : Insulator H P)
include h

theorem transverse {ρ : ℝ → M n} {p : Point} (h0 : ρ 0 = P p)
    (hd : DifferentiableAt ℝ ρ 0) (hr : LinearResponse (H p) (d P ey p) ρ) :
    HasDerivAt (fun t => (trace (ρ t * d H ex p)).re) (curvature P p).im 0 := by
  have he := ((linearized h0 hd.hasDerivAt).mp hr).unique (h.isolated p)
  have hh := (Complex.reCLM.comp (trCL n)).hasFDerivAt.comp_hasDerivAt 0
    (hd.hasDerivAt.mul_const (d H ex p))
  rw [he] at hh
  change HasDerivAt (fun t => (trace (ρ t * d H ex p)).re) (j H P p).re 0 at hh
  rwa [h.kubo,show (-Complex.I * curvature P p).re = (curvature P p).im by simp] at hh

theorem tknn : conductance H P = chern P := by
  unfold conductance chern
  have hx (p) : (j H P p).re = (curvature P p).im := by rw [h.kubo]; simp
  simp_rw [hx,im_cell (cont_curvature h.proj_reg)]
end Insulator


end
end FromAxioms.Hall
