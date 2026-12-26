import math.NullScalarProbe

/-!
# The modular image of a field probe

A boost about C+t carries the field at C+u to the field at
C+t+exp(2πs)(u−t). On the regulated field this is exact, provided
the rapidity window is translated at the same time.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open LightFrontShell

def zoom (t u s : ℝ) := t + Real.exp (2*π*s)*(u-t)

theorem zoom_zero (t u : ℝ) : zoom t u 0 = u := by simp [zoom]

theorem zoom_deriv (t u : ℝ) : HasDerivAt (zoom t u) (2*π*(u-t)) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*π)).exp).mul_const (u-t)).const_add t
  unfold zoom
  simpa using h

theorem shift_neg (s : ℝ) (p : Parameters) :
    shift (2 * -s) p = (π*s+p.1,p.2) := by
  simp only [shift,Prod.map,id_eq]
  congr 1
  ring

theorem momentum_shift (t s : ℝ) :
    momentum (π*s+t) = Real.exp (2*π*s) * momentum t := by
  rw [momentum,momentum,Real.exp_add,mul_pow,
    show 2*π*s = π*s+π*s by ring,Real.exp_add,sq]

theorem boost_ae (D : Cut) (s : ℝ) (x : One) :
    ⇑(D.boostAt (-s) x) =ᵐ[volume] fun p =>
      unit (momentum p.1 * D.height p.2) *
        (unit (momentum (π*s+p.1) * -D.height p.2) * x (π*s+p.1,p.2)) := by
  rw [Cut.boostAt_apply,← Cut.T_neg]
  filter_upwards [D.T_ae (U (2 * -s) (D.negative.T x)),U_ae (2 * -s) (D.negative.T x),
    (shift_preserve (2 * -s)).quasiMeasurePreserving.ae (D.negative.T_ae x)] with p h k j
  rw [h,k,j,shift_neg]
  rfl

theorem probe_motion (C D : Cut) (ℏ : ℝ) (z : ℂ) (u t s : ℝ) (n : ℕ)
    (h : ∀ y ∈ window z n, D.height y = C.height y + t) :
    D.boostAt (-s) (probe C ℏ z u 0 n) =
      probe C ℏ z (zoom t u s) (π*s) n := by
  classical
  apply Lp.ext
  filter_upwards [boost_ae D s (probe C ℏ z u 0 n),
    (shift_preserve (2 * -s)).quasiMeasurePreserving.ae (probe_ae C ℏ z u 0 n),
    probe_ae C ℏ z (zoom t u s) (π*s) n] with p a b c
  rw [shift_neg] at b
  rw [a,b,c]
  by_cases e : p.2 ∈ window z n
  · rw [ite_eq_left e,ite_eq_left e,h _ e,← mul_assoc,← mul_assoc,← unit_add,← unit_add]
    rw [momentum_shift]
    simp only [ofReal_add,ofReal_zero,add_zero,add_comm ((↑(π*s : ℝ)):ℂ)]
    congr 2
    unfold zoom
    ring
  rw [ite_eq_right e,ite_eq_right e,mul_zero,mul_zero]

theorem inside (C : Cut) (z : ℂ) (A : ℝ) {y : ℂ} (h : y ∈ interior (Disk.disk z A))
    (t : ℝ) : ∀ᶠ n in atTop, ∀ p ∈ window y n,
      ((Disk.region z A).moveBy C t).height p = C.height p + t := by
  filter_upwards [window_shrink y (mem_interior_iff_mem_nhds.mp h)] with n hn p hp
  rw [Disk.moved,indicator_of_mem (hn p hp)]

theorem outside (C : Cut) (z : ℂ) (A : ℝ) {y : ℂ} (h : y ∉ Disk.disk z A)
    (t : ℝ) : ∀ᶠ n in atTop, ∀ p ∈ window y n,
      ((Disk.region z A).moveBy C t).height p = C.height p + 0 := by
  have k : (Disk.disk z A)ᶜ ∈ 𝓝 y := Metric.isClosed_closedBall.isOpen_compl.mem_nhds h
  filter_upwards [window_shrink y k] with n hn p hp
  rw [Disk.moved,indicator_of_notMem (hn p hp)]

end
end Theory.NullStress
