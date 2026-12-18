import math.WilsonAxes

/-!
# A cone of diagonal tests determines a symmetric tensor

The entries may be functions. In particular they can be tested
for membership in a space of functions with a fixed decay rate.
The angular restriction keeps all time projections uniformly large.
-/

set_option autoImplicit false

namespace Theory.WilsonAxes
noncomputable section
open Filter Topology Set Matrix
open scoped InnerProductSpace

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Module ℝ X]

theorem inverse_column {i : ι} {v : Vec ι} {R : Frame ι}
    (h : rot R v = axis i) (j : ι) : (R⁻¹).val j i = v j := by
  have e : rot R⁻¹ (axis i) = v := by
    rw [← h,rot,rot,← product,UnitaryGroup.inv_val,
      mem_unitaryGroup_iff'.mp R.property,identity_apply]
  have u := congrArg (fun x : Vec ι => x j) e
  simp only [rot,toEuclideanLin,toLpLin_apply,axis] at u
  change ((R⁻¹).val *ᵥ Pi.single i 1) j = v j at u
  simpa [mulVec_single,col] using u

def radial (F : ι → ι → X) (x : Vec ι) :=
  ∑ i, ∑ j, (x i * x j) • F i j

omit [DecidableEq ι] in
theorem radial_smul (F : ι → ι → X) (a : ℝ) (x : Vec ι) :
    radial F (a • x) = (a*a) • radial F x := by
  simp only [radial,Finset.smul_sum,smul_smul,PiLp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm a]

omit [DecidableEq ι] in
theorem radial_pair (F : ι → ι → X) (x y : Vec ι) :
    radial F (x+y) + radial F (x-y) = (2:ℝ) • (radial F x + radial F y) := by
  simp only [radial,PiLp.add_apply,PiLp.sub_apply,← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_smul,← add_smul,smul_smul]
  congr 1
  ring


omit [DecidableEq ι] in
theorem combine (F : ι → ι → X) (u v : Vec ι) :
    radial F (u+v) = radial F u + radial F v +
      (∑ i, ∑ j, (u i * v j) • F i j) + ∑ i, ∑ j, (v i * u j) • F i j := by
  simp only [radial,PiLp.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_smul,← add_smul,← add_smul]
  congr 1
  ring

theorem mixed (F : ι → ι → X) (a b : ι) :
    (∑ i, ∑ j, (axis a i * axis b j) • F i j) = F a b := by
  simp [axis,mul_ite,ite_smul]

theorem probe (F : ι → ι → X) (a b : ι) :
    radial F (axis a + axis b) =
      radial F (axis a) + radial F (axis b) + F a b + F b a := by
  rw [combine,mixed,mixed]


theorem recover (S : Submodule ℝ X) (F : ι → ι → X) (s : ∀ i j, F i j = F j i)
    (t : ι) (u : ∀ v : Vec ι, ‖v‖ = 1 → 3/4 ≤ v t → radial F v ∈ S) :
    ∀ i j, F i j ∈ S := by
  have k (v : Vec ι) (p : 0 < v t) (h : 3/4 * ‖v‖ ≤ v t) : radial F v ∈ S := by
    have b : 0 < ‖v‖ := norm_pos_iff.mpr (by intro e; rw [e] at p; exact lt_irrefl _ p)
    have n : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ b.ne']
    have a := u _ n (by rw [PiLp.smul_apply,smul_eq_mul,le_inv_mul_iff₀ b,mul_comm]; exact h)
    rwa [radial_smul,S.smul_mem_iff (by positivity : ‖v‖⁻¹ * ‖v‖⁻¹ ≠ 0)] at a
  have m (x : Vec ι) : radial F x ∈ S := by
    let r : ℝ := 7*‖x‖+1
    have p : 0 < r := by dsimp [r]; positivity
    let y := r • axis t
    have j : y t = r := by simp [y,axis]
    have e : ‖y‖ = r := by rw [norm_smul,axis_norm,Real.norm_of_nonneg p.le,mul_one]
    have d : |x t| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x t
    obtain ⟨l,g⟩ := abs_le.mp d
    have a := norm_add_le y x
    have b := norm_sub_le y x
    rw [e] at a b
    have c : 7*‖x‖+1 = r := rfl
    have f := k (y+x) (by rw [PiLp.add_apply,j]; linarith)
      (by rw [PiLp.add_apply,j]; linarith)
    have f' := k (y-x) (by rw [PiLp.sub_apply,j]; linarith)
      (by rw [PiLp.sub_apply,j]; linarith)
    have z := S.add_mem f f'
    rw [radial_pair,S.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)] at z
    exact (S.add_mem_iff_right (k y (by rwa [j]) (by rw [e,j]; linarith))).mp z
  intro i j
  have h := m (axis i + axis j)
  rw [probe,s j i,add_assoc (_+_),← two_smul ℝ] at h
  exact (S.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp
    ((S.add_mem_iff_right (S.add_mem (m _) (m _))).mp h)


/-- Exponential control uniform in a second nonnegative displacement.
No rate is lost under finite linear combinations. -/
def tails (α : ℝ) : Submodule ℝ (ℝ → ℝ → ℝ) where
  carrier := {g | ∃ K : ℝ, 0 ≤ K ∧ ∀ t s, 1 ≤ t → 0 ≤ s →
    |g t s| ≤ K * Real.exp (-α*t)}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨M,h,a⟩ ⟨N,k,b⟩
    refine ⟨M+N,add_nonneg h k,?_⟩
    intro t s i j
    rw [add_mul]
    exact (abs_add_le (f t s) (g t s)).trans (add_le_add (a t s i j) (b t s i j))
  smul_mem' := by
    rintro c f ⟨M,h,a⟩
    refine ⟨|c| * M,mul_nonneg (abs_nonneg _) h,?_⟩
    intro t s i j
    change |c * f t s| ≤ _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a t s i j) (abs_nonneg _)

/-- A two-point square can use half the exponent of a linear bound. -/
theorem tail_square {α : ℝ} {f : ℝ → ℝ → ℝ} (h : f ∈ tails α) :
    ∃ A : ℝ, 0 < A ∧ ∀ t s, 1 ≤ t → 0 ≤ s → f t s ≤ (A * Real.exp (-(α/2)*t))^2 := by
  obtain ⟨K,p,k⟩ := h
  refine ⟨Real.sqrt (K+1),by positivity,?_⟩
  intro t s ht hs
  rw [mul_pow,Real.sq_sqrt (by positivity),sq,← Real.exp_add,
    show -(α/2)*t + -(α/2)*t = -α*t by ring]
  exact ((le_abs_self _).trans (k t s ht hs)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)


end
end Theory.WilsonAxes
