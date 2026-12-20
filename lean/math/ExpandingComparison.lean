import math.ExpandingHistory
import math.OrderedIntegral

/-!
# Exact comparison of two expanding histories

Subtract the equations for the two scales and rationalize the square
roots. A positive integrating factor puts the result in the form of
two weighted primitives. The coefficients multiplying these primitives
are exactly the three parameter differences, even for widely separated
parameters. This is a finite difference identity.
-/
namespace Theory.ExpandingHistory
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ExpandingProbe Set Real OrderedVolume

abbrev spanTime := Icc (0:ℝ) (1/4)
variable {P Q : Parameters} (A : History P) (B : History Q)
  {s t : ℝ}

def extended (t : ℝ) := A.a (clip 0 (1/4) t)

theorem extended_cont : Continuous (extended A) :=
  (show ContinuousOn A.a spanTime from fun x hx =>
    (A.evolves x hx).2.1.continuousAt.continuousWithinAt).comp_continuous (clip_cont _ _)
      (clip_mem (by norm_num))

theorem extended_range (s : ℝ) : extended A s ∈ Icc (1:ℝ) 2 :=
  (A.evolves _ (clip_mem (by norm_num) s)).1

theorem extended_eq (h : t ∈ spanTime) : extended A t = A.a t := by rw [extended,clip_eq h]

def vel (t : ℝ) := speed P (extended A t)

theorem vel_cont : Continuous (vel A) := (speed_cont P).comp (extended_cont A)

theorem vel_range (s : ℝ) : vel A s ∈ Icc (1/2:ℝ) 2 := speed_range P _

theorem da (h : t ∈ spanTime) : HasDerivAt A.a (vel A t) t := by
  have e := A.evolves t h
  rw [vel,extended_eq A h,speed_eq P e.1]
  exact e.2.1

theorem scale_growth (s t : ℝ) (a : 0 ≤ s) (b : s ≤ t) (c : t ≤ 1/4) :
    (t-s)/2 ≤ extended A t-extended A s := by
  have z : Icc s t ⊆ spanTime := Icc_subset_Icc a c
  obtain ⟨r,_,e⟩ := difference b (fun x hx => da A (z hx))
  rw [extended_eq A (z (right_mem_Icc.mpr b)),extended_eq A (z (left_mem_Icc.mpr b)),e]
  linarith [mul_le_mul_of_nonneg_right (vel_range A r).1 (sub_nonneg.mpr b)]

def params (P Q : Parameters) : Row := ![P.κ-Q.κ, -3*(P.k-Q.k), P.Λ-Q.Λ]

def tests (t : ℝ) := basis (extended A t)

theorem tests_cont : Continuous (tests A) := by
  have u := extended_cont A
  apply continuous_pi
  intro i
  fin_cases i <;> simp [tests,basis] <;> fun_prop

theorem tests_bound (s : ℝ) : Bounded 16 (tests A s) := by
  obtain ⟨u,v⟩ := extended_range A s
  have x : 0 ≤ extended A s := by linarith
  have m : extended A s ^ 2 ≤ 4 := by nlinarith
  have n : extended A s ^ 4 ≤ 16 := by nlinarith [sq_nonneg (extended A s)]
  intro i
  rw [abs_le]
  fin_cases i <;> simp [tests,basis] <;> constructor <;> nlinarith [sq_nonneg (extended A s ^ 2)]

theorem tests_lower {d : ℝ} (hd : 0 ≤ d) : Lower (tests A) (1/4) d (d^3/32) :=
  basis_lower (fun t _ => (extended_range A t).1) (scale_growth A) hd

def factor (s : ℝ) := (3*(vel A s+vel B s))⁻¹

theorem denominator (s : ℝ) : 0 < 3*(vel A s+vel B s) := by
  linarith [(vel_range A s).1,(vel_range B s).1]

theorem factor_cont : Continuous (factor A B) :=
  (continuous_const.mul ((vel_cont A).add (vel_cont B))).inv₀
    (fun s => (denominator A B s).ne')

theorem factor_range (s : ℝ) : factor A B s ∈ Icc (1/12:ℝ) (1/3) := by
  obtain ⟨l,u⟩ := vel_range A s
  obtain ⟨m,v⟩ := vel_range B s
  rw [factor,← one_div]
  constructor <;> rw [div_le_div_iff₀] <;>
    first | exact denominator _ _ _ | norm_num <;> linarith

def divided (s : ℝ) :=
  Q.κ*(18/25) + Q.Λ*(extended A s+extended B s)*(extended A s^2+extended B s^2)
    - 3*Q.k*(extended A s+extended B s)

def drift (s : ℝ) := factor A B s * divided A B s

theorem drift_cont : Continuous (drift A B) := by
  have a := extended_cont A
  have b := extended_cont B
  have f := factor_cont A B
  unfold drift divided
  fun_prop

theorem divided_bound (s : ℝ) : |divided A B s| ≤ 6 := by
  obtain ⟨a,b⟩ := extended_range A s
  obtain ⟨c,d⟩ := extended_range B s
  obtain ⟨l,u⟩ := Q.matter
  have e : |extended A s+extended B s| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have f : |extended A s^2+extended B s^2| ≤ 8 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have j : |Q.κ| ≤ 4 := abs_le.mpr ⟨by linarith,u⟩
  rw [divided]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 18/25 by norm_num),
    abs_of_pos (show (0:ℝ) < 3 by norm_num)]
  calc
    _ ≤ 4*(18/25:ℝ)+(1/100)*4*8+3*(1/100)*4 := by
      gcongr <;> first | exact Q.vacuum | exact Q.curvature
    _ ≤ 6 := by norm_num

theorem drift_bound (s : ℝ) : |drift A B s| ≤ 2 := by
  obtain ⟨l,u⟩ := factor_range A B s
  rw [drift,abs_mul,abs_of_pos (show 0 < factor A B s by linarith)]
  exact (mul_le_mul u (divided_bound A B s) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem split (s : ℝ) :
    vel A s-vel B s =
    drift A B s*(extended A s-extended B s) + factor A B s * dot (tests A s) (params P Q) := by
  have h := speed_sq P (extended_range A s)
  have k := speed_sq Q (extended_range B s)
  change vel A s ^ 2 = P.speedSq (extended A s) at h
  change vel B s ^ 2 = Q.speedSq (extended B s) at k
  have e : vel A s + vel B s ≠ 0 := by linarith [(denominator A B s)]
  simp [drift,factor,divided,tests,basis,params,dot]
  unfold Parameters.speedSq at h k
  field_simp
  linear_combination 75*h - 75*k

end
end Theory.ExpandingHistory
