import FromAxioms.LocalCommutator

/-!
# A weighted Lieb–Robinson bound on a finite interaction graph

Include the probe among the labels. Its neighbor set contains just the
interaction terms touching the probe. For every label i the remainder
of the generator commutes with A i. The derivative of a weighted vector
of rotated commutators is controlled in the supremum norm.
-/
namespace FromAxioms.LocalCommutator
open Real Set
noncomputable section
variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [StarRing E] [CStarRing E] [StarModule ℝ E] [Fintype ι]

structure Network (E ι : Type*) [NormedRing E] [StarRing E] where
  H : E
  A : ι → E
  nbr : ι → Finset ι
  localize : ∀ i, Commute (H - ∑ j ∈ nbr i, A j) (A i)
  skew : ∀ i, star (H - ∑ j ∈ nbr i, A j) = -(H - ∑ j ∈ nbr i, A j)

namespace Network
variable (N : Network E ι) (w : ι → ℝ) (B : ℝ → E)
def away (i : ι) := N.H - ∑ j ∈ N.nbr i, N.A j
def profile (t : ℝ) (i : ι) := w i • rotate (N.away i) (comm (N.A i) (B t)) t
def rate (t : ℝ) (i : ι) := w i • rotate (N.away i)
  (comm (N.A i) (comm (N.H - N.away i) (B t))) t

omit [CStarRing E] [StarModule ℝ E] [Fintype ι] in
theorem diff (evol : ∀ t, HasDerivAt B (comm N.H (B t)) t) (t : ℝ) :
    HasDerivAt (N.profile w B) (N.rate w B t) t :=
  hasDerivAt_pi.mpr fun i => (derivative (N.localize i) (evol t)).const_smul (w i)

omit [Fintype ι] in
theorem size (hw : ∀ i, 0 < w i) (t : ℝ) (i : ι) :
    ‖N.profile w B t i‖ = w i * ‖comm (N.A i) (B t)‖ := by
  rw [profile,norm_smul,Real.norm_of_nonneg (hw i).le,rotate_norm (S:=N.away i) (N.skew i)]

def speed (i : ι) := 2 * ‖N.A i‖ * ∑ j ∈ N.nbr i, w i / w j

theorem rate_le (hw : ∀ i, 0 < w i) {v : ℝ} (hv : 0 ≤ v) (h : ∀ i, N.speed w i ≤ v)
    (t : ℝ) : ‖N.rate w B t‖ ≤ v * ‖N.profile w B t‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [rate,norm_smul,Real.norm_of_nonneg (hw i).le,rotate_norm (S:=N.away i) (N.skew i)]
  have e : comm (N.H - N.away i) (B t) = ∑ j ∈ N.nbr i, comm (N.A j) (B t) := by
    simp only [away,sub_sub_cancel,comm,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (comm_estimate _ _) (hw i).le).trans ?_
  rw [e,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  rw [speed,mul_assoc (2 * ‖N.A i‖) (∑ j ∈ N.nbr i, w i / w j) _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw i).le).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have e' := norm_le_pi_norm (N.profile w B t) j
  rw [N.size w B hw] at e'
  rw [div_mul_eq_mul_div,le_div_iff₀ (hw j)]
  nlinarith [mul_le_mul_of_nonneg_left e' (hw i).le]

theorem propagation (hw : ∀ i, 0 < w i) {v C : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ C)
    (speed_le : ∀ i, N.speed w i ≤ v)
    (evol : ∀ t, HasDerivAt B (comm N.H (B t)) t)
    (init : ∀ i, w i * ‖comm (N.A i) (B 0)‖ ≤ C)
    (i : ι) (zero : comm (N.A i) (B 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    w i * ‖comm (N.A i) (B t)‖ ≤ C * (v*t) * exp (v*t) := by
  have start : ‖N.profile w B 0‖ ≤ C := (pi_norm_le_iff_of_nonneg hc).mpr
    fun j => by rw [N.size w B hw]; exact init j
  have g (s : ℝ) (hs : s ∈ Icc 0 t) : ‖N.profile w B s‖ ≤ C*exp (v*s) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=t) (K:=v) (ε:=0)
      (fun r _ => (N.diff w B evol r).continuousAt.continuousWithinAt)
      (fun r _ => (N.diff w B evol r).hasDerivWithinAt) start
      (fun r _ => by rw [add_zero]; exact N.rate_le w B hw hv speed_le r) s hs
    rwa [gronwallBound_ε0,sub_zero] at h
  have step (s : ℝ) (hs : s ∈ Ico 0 t) : ‖N.rate w B s i‖ ≤ v*(C*exp (v*t)) := by
    refine (norm_le_pi_norm (N.rate w B s) i).trans ((N.rate_le w B hw hv speed_le s).trans ?_)
    exact mul_le_mul_of_nonneg_left ((g s (Ico_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_left (exp_monotone (mul_le_mul_of_nonneg_left hs.2.le hv)) hc)) hv
  have b := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun s => N.profile w B s i) (f':=fun s => N.rate w B s i)
    (fun s _ => (hasDerivAt_pi.mp (N.diff w B evol s) i).hasDerivWithinAt) step t
    (right_mem_Icc.mpr ht)
  have e : N.profile w B 0 i = 0 := by rw [profile,zero,LocalCommutator.start,smul_zero]
  rw [e,sub_zero,sub_zero,N.size w B hw] at b
  linarith
end Network
end
end FromAxioms.LocalCommutator
