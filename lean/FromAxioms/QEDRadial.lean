import FromAxioms.QEDAngular
import FromAxioms.PVRadius

/-!
# Regulated one-loop form factors before momentum subtraction

Here M = m² and R is a positive increment of mass squared. On the
closed line use species M, M+R, M+2R with weights 1, −2, 1. On the
open line subtract the signed pair of mass squared M+R. After the
common radial limit we integrate over the Feynman parameter.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology
open QEDScattering (SpinMatrix Four)
open Complex (I)
open Matrix (trace)

def loopFactor (e : ℝ) := e^2/(16*π^2)

theorem pair_pos (q : Four) : 0 ≤ pair q q := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem photon_pos {M s x : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < photonD M s x :=
  add_pos_of_pos_of_nonneg hM (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hs)

theorem fermion_pos {M s x : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < fermionD M s x :=
  add_pos_of_pos_of_nonneg hM (mul_nonneg (sub_nonneg.mpr hx.2) hs)

def radial (a b q : Four) (M x T : ℝ) :=
  ∫ t in (0:ℝ)..T, mean (√t) (centered a b q M x) * density (photonD M (pair q q) x) t

variable {M s x R T : ℝ}

theorem radial_eval (a b q : Four) (hM : 0 < M) (hx : x ∈ Icc (0:ℝ) 1) (hT : 0 ≤ T) :
    radial a b q M x T =
      2*u x*transverse a b q * L (photonD M (pair q q) x) T -
        pair a b * H (photonD M (pair q q) x) T := by
  let D := photonD M (pair q q) x
  have hc := density_cont (photon_pos hM (pair_pos q) hx) hT
  have hh : ContinuousOn (surface D) (uIcc 0 T) := ContinuousOn.mul (by fun_prop) hc
  rw [radial,L,H,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable.const_mul _)
      (hh.intervalIntegrable.const_mul _)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  dsimp only [D]
  rw [angular,Real.sq_sqrt ht.1,surface]
  ring

def bubble (a b q : Four) (M R x T : ℝ) :=
  4 * twice (fun d => radial a b q d x T) M R

theorem bubble_limit (a b q : Four) (hM : 0 < M) (hR : 0 < R) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (bubble a b q M R x) atTop
      (𝓝 (transverse a b q * (8*u x*pvLog (photonD M (pair q q) x) R))) := by
  have hd := photon_pos hM (pair_pos q) hx
  have h := ((logarithm hd hR).const_mul (8*u x*transverse a b q)).sub
    ((no_surface hd hR).const_mul (4*pair a b))
  rw [mul_zero,sub_zero,mul_assoc (8*u x),mul_left_comm] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T ht
  have hs (y : ℝ) : photonD (M+y) (pair q q) x = photonD M (pair q q) x + y := by
    unfold photonD; ring
  simp only [bubble,twice,radial_eval a b q hM hx ht,
    radial_eval a b q (show 0 < M+R by positivity) hx ht,
    radial_eval a b q (show 0 < M+2*R by positivity) hx ht,hs]
  ring


def openLog (D R : ℝ) := log (D+R) - log D

/-- At the zero-measure endpoint x = 0 use the continuous extension
of the log difference after cancelling x in the ratio. -/
theorem electron_limit (hM : 0 < M) (hs : 0 ≤ s) (hR : 0 < R) (hx : x ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun T => L (x * fermionD M s x) T - L (x * fermionD (M+R) s x) T)
      atTop (𝓝 (openLog (fermionD M s x) R)) := by
  have hd := fermion_pos hM hs (Ioc_subset_Icc_self hx)
  have hp : fermionD (M+R) s x = fermionD M s x + R := by unfold fermionD; ring
  rw [hp]
  have h' := difference (mul_pos hx.1 hd) (mul_pos hx.1 (add_pos hd hR))
  rw [log_mul hx.1.ne' (add_pos hd hR).ne',log_mul hx.1.ne' hd.ne',add_sub_add_left_eq_sub] at h'
  exact h'

def photon (e M R s : ℝ) :=
  loopFactor e * ∫ x in (0:ℝ)..1, 8*u x*pvLog (photonD M s x) R

def polarization (e M R : ℝ) (a b q : Four) :=
  loopFactor e * ∫ x in (0:ℝ)..1, transverse a b q * (8*u x*pvLog (photonD M (pair q q) x) R)

theorem decomposition (e M R : ℝ) (a b q : Four) :
    polarization e M R a b q = transverse a b q * photon e M R (pair q q) := by
  rw [polarization,intervalIntegral.integral_const_mul,photon,mul_left_comm]

theorem transversality (e M R : ℝ) (a q : Four) :
    polarization e M R q a q = 0 ∧ polarization e M R a q q = 0 := by
  simp only [decomposition,(gauge a q).1,(gauge a q).2,zero_mul,and_self]


end
end FromAxioms.QEDLoop
