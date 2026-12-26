import math.BMNFullChain

/-!
# An exact eigenvalue criterion on all the cyclic modes
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Matrix Finset
variable {J n : ℕ} {e g : ℝ}

def Regular (J : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) :=
  ∀ m : ℕ, 2*m ≤ J → m ≠ n → bare J g m - e ≠ 0

def channel (J : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) (m : ℕ) :=
  if m = n then 0 else coupling J g m ^ 2 / (bare J g m - e)

def feedback (J : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) :=
  spacing J * ∑ j : Index J, channel J g n e j.val

def scalar (J : ℕ) (g : ℝ) (n : ℕ) (e : ℝ) :=
  (e-bare J g n)*(1-feedback J g n e) + spacing J * coupling J g n^2

def profile (J : ℕ) (g : ℝ) (n : ℕ) (e y c : ℝ) : Coefficients J :=
  fun i => if i.val = n then y else spacing J * coupling J g i.val * c / (bare J g i.val-e)

theorem profile_moment (hn : 2*n ≤ J) (g e y c : ℝ) :
    moment J g (profile J g n e y c) = coupling J g n * y + feedback J g n e * c := by
  have a : coupling J g n * y = ∑ j : Index J,
      if j.val = n then coupling J g j.val*y else 0 := by
    let i : Index J := ⟨n,by omega⟩
    have eq (j : Index J) : j.val = n ↔ j = i := ⟨fun t => Fin.ext t,fun t => congrArg Fin.val t⟩
    simp only [eq,sum_ite_eq',mem_univ,ite_true]
    rfl
  rw [moment,feedback,a,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val = n
  · simp [profile,channel,h]
  simp only [profile,channel,ite_eq_right h]
  ring

theorem root_of_level (hJ : 2 ≤ J) (hn : 2*n ≤ J) (r : Regular J g n e)
    (v : 1-feedback J g n e ≠ 0) (h : Actual J g e) : scalar J g n e = 0 := by
  obtain ⟨x,nz,hx⟩ := (full_iff hJ g e).mp h
  let i : Index J := ⟨n,by omega⟩
  let c := moment J g x
  have a : x = profile J g n e (x i) c := by
    funext j
    by_cases d : j.val = n
    · exact (congrArg x (show j = i from Fin.ext d)).trans (ite_eq_left d).symm
    rw [profile,ite_eq_right d,eq_div_iff (r _ (within j) d),mul_comm]
    exact hx j
  have p : (1-feedback J g n e)*c = coupling J g n * x i := by
    have t := profile_moment hn g e (x i) c
    rw [← a] at t
    change c = _ at t
    linear_combination t
  have y : x i ≠ 0 := by
    intro f
    rw [f,mul_zero] at p
    have cc := (mul_eq_zero.mp p).resolve_left v
    rw [cc,f] at a
    apply nz
    rw [a]
    funext j
    simp [profile]
  have u : (bare J g n-e)*x i = spacing J * coupling J g n * c := hx i
  refine ((mul_eq_zero (b := x i)).mp ?_).resolve_right y
  unfold scalar
  linear_combination -(1-feedback J g n e)*u - spacing J * coupling J g n * p

theorem level_of_root (hJ : 2 ≤ J) (hn : 2*n ≤ J) (r : Regular J g n e)
    (v : 1-feedback J g n e ≠ 0) (h : scalar J g n e = 0) : Actual J g e := by
  let x := profile J g n e (1-feedback J g n e) (coupling J g n)
  have c : moment J g x = coupling J g n := by
    unfold x
    rw [profile_moment hn]
    ring
  apply (full_iff hJ g e).mpr
  refine ⟨x,?_,?_⟩
  · intro a
    have b := congrFun a (⟨n,by omega⟩ : Index J)
    apply v
    simpa only [x,profile,ite_true,Pi.zero_apply] using b
  intro j
  rw [c]
  by_cases a : j.val = n
  · simp only [x,profile,a,ite_true]
    unfold scalar at h
    linear_combination -h
  simp only [x,profile,ite_eq_right a]
  exact mul_div_cancel₀ _ (r _ (within j) a)

end
end Theory.PlaneWave.FullTrace
