import math.HigherSpin

/-!
# Energy scaling of a soft response

Use the leading soft factor with fixed weights, a fixed emitted momentum
and fixed polarization. Rescale every hard null momentum by the same
positive number. The numerator acquires j powers of that number and
the denominator one. A separate test compares one beam with two
collinear copies carrying the same total energy.
-/

namespace Theory.SoftScaling

open HigherSpin
noncomputable section

abbrev Four := Fin 4 → ℂ

variable {ι : Type*} [Fintype ι]

def rescale (r : ℝ) (p : ι → Four) : ι → Four := fun i => (r : ℂ) • p i

theorem pairing (r : ℝ) (p q : Four) : mink ((r : ℂ) • p) q = r * mink p q := by
  simp only [mink,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype ι] in
theorem null_rescale (p : ι → Four) (h : ∀ i, mink (p i) (p i) = 0)
    (r : ℝ) (i : ι) : mink (rescale r p i) (rescale r p i) = 0 := by
  change mink ((r : ℂ) • p i) ((r : ℂ) • p i) = _
  have e : mink (p i) ((r : ℂ) • p i) = r * mink (p i) (p i) := by
    simp only [mink,Pi.smul_apply,smul_eq_mul]
    ring
  rw [pairing,e,h,mul_zero,mul_zero]

/-- Common hard-energy scaling, with the soft momentum held fixed.
Multiplication by r keeps the formula valid for spin zero too. -/
theorem homogeneous (j : ℕ) (w : ι → ℂ) (p : ι → Four) (q e : Four) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * soft j w (rescale r p) q e = (r : ℂ)^j * soft j w p q e := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [soft,rescale,pairing,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn]
  ring

def copies {α : Type*} (f : ι → α) : Bool × ι → α := fun z => f z.2

theorem doubled (j : ℕ) (w : ι → ℂ) (p : ι → Four) (q e : Four) :
    soft j (copies w) (copies p) q e = 2 * soft j w p q e := by
  simp [soft,copies,Fintype.sum_prod_type,two_mul]

/-- Replacing each ray by two parallel rays of half its energy, each
with the full coupling, leaves this leading response unchanged. -/
def SplitInvariant (j : ℕ) (w : ι → ℂ) (p : ι → Four) (q e : Four) : Prop :=
  soft j w (rescale 2 p) q e = soft j (copies w) (copies p) q e

theorem split_iff (j : ℕ) (w : ι → ℂ) (p : ι → Four) (q e : Four) :
    SplitInvariant j w p q e ↔ j = 2 ∨ soft j w p q e = 0 := by
  have h := homogeneous j w p q e (r := 2) (by norm_num)
  norm_num only [Complex.ofReal_ofNat] at h
  rw [SplitInvariant, doubled]
  constructor
  · intro he
    rw [he] at h
    by_cases hz : soft j w p q e = 0
    · exact .inr hz
    left
    have hp : (2:ℂ)^j = 2^2 := mul_right_cancel₀ hz (h.symm.trans (by ring))
    have hn : (2:ℕ)^j = 2^2 := by exact_mod_cast hp
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hn
  · rintro (rfl|hz)
    · exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (h.trans (by ring))
    · rw [hz,mul_zero] at h
      rw [hz,mul_zero]
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- Kinematics for the scaling test. All hard rays are future null,
the external momenta balance, and the emitted polarization is physical. -/
structure Rays (ι : Type*) [Fintype ι] where
  incoming : ι → Bool
  p : ι → Four
  real_momentum : ∀ i j, (p i j).im = 0
  positive : ∀ i, 0 < (p i 0).re
  null : ∀ i, mink (p i) (p i) = 0
  balance : ∑ i, (if incoming i then -p i else p i) = 0
  q : Four
  e : Four
  real_emission : ∀ j, (q j).im = 0
  forward : 0 < (q 0).re
  emitted : mink q q = 0 ∧ mink e q = 0 ∧ mink e e = 0
  regular : ∀ i, mink (p i) q ≠ 0

def signed (x : Rays ι) (g : ι → ℂ) (i : ι) : ℂ := if x.incoming i then -g i else g i

attribute [local simp] vec4_2 vec4_3

/-- Two incoming beams along ±x scatter into beams along ±y. -/
def rightAngle : Rays (Fin 4) where
  incoming := ![true,true,false,false]
  p := ![![1,1,0,0], ![1,-1,0,0], ![1,0,1,0], ![1,0,-1,0]]
  real_momentum := by intro i j; fin_cases i <;> fin_cases j <;> simp
  positive := by intro i; fin_cases i <;> simp
  null := by intro i; fin_cases i <;> norm_num [mink]
  balance := by
    rw [Fin.sum_univ_four]
    funext i
    fin_cases i <;> norm_num
  q := qUp
  e := pol
  real_emission := by intro j; fin_cases j <;> simp [qUp]
  forward := by simp [qUp]
  emitted := ⟨polarization_is_physical.2.2,polarization_is_physical.1,
    polarization_is_physical.2.1⟩
  regular := by intro i; fin_cases i <;> norm_num [mink,qUp]

/-- A nonzero example with equal couplings. No generic non-cancellation
of a soft sum is presumed. -/
theorem signal (g : ℂ) :
    soft 2 (signed rightAngle (fun _ => g)) rightAngle.p rightAngle.q rightAngle.e = 4*g := by
  simp [soft,signed,rightAngle,mink,qUp,pol,Fin.sum_univ_four,Complex.I_sq]
  ring

theorem silent (j : ℕ) (hj : j = 0 ∨ j = 1) (g : ℂ) :
    soft j (signed rightAngle (fun _ => g)) rightAngle.p rightAngle.q rightAngle.e = 0 := by
  rcases hj with rfl|rfl <;> simp [soft,signed,rightAngle,mink,qUp,pol,Fin.sum_univ_four] <;> ring

end
end Theory.SoftScaling
