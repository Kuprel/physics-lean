import FromAxioms.QEDNumerator

/-!
# Combining denominators and centering the loop momentum

Use a real Feynman parameter. Write M for mass squared. The external
invariant s is nonnegative in the Euclidean region.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology
open QEDScattering (SpinMatrix Four)
open Complex (I)
open Matrix (trace)

def u (x : ℝ) := x * (1-x)
def photonD (M s x : ℝ) := M + u x * s
def fermionD (M s x : ℝ) := M + (1-x)*s
def mix (a b x : ℝ) := x*a + (1-x)*b

theorem feynman {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0:ℝ)..1, 1 / (mix a b x)^2) = 1/(a*b) := by
  have h (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : 0 < mix a b x := by
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.1.eq_or_lt with rfl | h
    · simpa [mix]
    exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hx.2) hb.le)
  have hd : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun y => y/(mix a b y * b)) (1/(mix a b x)^2) x := by
    intro x hx
    have hm := h x hx
    have hg : HasDerivAt (mix a b) (a-b) x := by
      unfold mix
      simpa [sub_eq_add_neg] using! (((hasDerivAt_id' x).mul_const a).add
        (((hasDerivAt_id' x).const_sub 1).mul_const b))
    convert (hasDerivAt_id' x).div (hg.mul_const b) (by positivity) using 1
    all_goals try rfl
    field_simp
    unfold mix
    ring
  have hc : ContinuousOn (fun x => 1/(mix a b x)^2) (uIcc (0:ℝ) 1) :=
    continuousOn_const.div ((show Continuous (mix a b) by unfold mix; fun_prop).continuousOn.pow _)
      (fun x hx => pow_ne_zero _ (h x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [mix]

def shift (z : Four) (x : ℝ) (q : Four) := z + x • q

theorem right_shift (a z q : Four) (x : ℝ) :
    pair a (shift z x q) = pair a z + x * pair a q := by
  unfold pair shift
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem left_shift (a z q : Four) (x : ℝ) :
    pair (shift z x q) a = pair z a + x * pair q a := by
  rw [pair_comm,right_shift,pair_comm a z,pair_comm a q]

def kinetic (M : ℝ) (k : Four) := pair k k + M

theorem denominators (M x : ℝ) (z q : Four) :
    mix (kinetic M (shift z (1-x) q)) (kinetic M (shift z (-x) q)) x =
      pair z z + photonD M (pair q q) x ∧
    mix (kinetic M (shift z (1-x) q)) (kinetic 0 (shift z (-x) q)) x =
      pair z z + x * fermionD M (pair q q) x := by
  simp only [mix,kinetic,right_shift,left_shift,pair_comm q z,photonD,fermionD,u]
  constructor <;> ring


end
end FromAxioms.QEDLoop
