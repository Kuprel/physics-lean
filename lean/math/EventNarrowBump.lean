import math.EventFiniteKernel
import math.EventShellShape

/-!
# Perturb either a sampled value or its derivative

A compactly supported polynomial and its product with the
central displacement have prescribed values and derivatives.
The second family keeps a bounded slope as the support shrinks.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

def cap (t : ℝ) := Shell.cut 1 (t^2)
def peak (t : ℝ) := cap t ^ 2
def slope (t : ℝ) := -4*t*cap t

theorem peak_deriv (t : ℝ) : HasDerivAt peak (slope t) t := by
  apply ((Shell.cut_pow 1 (t^2) 2 (by decide)).comp (h:=fun x : ℝ => x^2) t
    ((hasDerivAt_id' t).pow 2)).congr_deriv
  norm_num [slope,cap]
  ring

theorem height (t : ℝ) : 0 ≤ peak t ∧ peak t ≤ 1 := by
  have q : cap t ≤ 1 := max_le (sub_le_self _ (sq_nonneg _)) zero_le_one
  exact ⟨sq_nonneg _,pow_le_one₀ (le_max_right _ _) q⟩

theorem edge (t : ℝ) (h : 1 ≤ |t|) : peak t = 0 ∧ slope t = 0 := by
  have p := pow_le_pow_left₀ zero_le_one h 2
  rw [sq_abs,one_pow] at p
  simp [peak,slope,cap,Shell.cut,max_eq_right (sub_nonpos.mpr p)]

theorem slope_bound (t : ℝ) : |t*slope t| ≤ 4 := by
  rcases le_total 1 |t| with h|h
  · rw [(edge t h).2,mul_zero,abs_zero]
    norm_num
  have q : cap t ≤ 1 := max_le (sub_le_self _ (sq_nonneg _)) zero_le_one
  have c : 0 ≤ cap t := le_max_right _ _
  rw [slope,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ cap t from le_max_right _ _),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    |t| * (4 * |t| * cap t) ≤ 1*(4*1*1) := by gcongr
    _ = 4 := by norm_num

def scale (n : ℕ) : ℝ := n+1

def raw (R a b : ℝ) (n : ℕ) (r : ℝ) : ℝ × ℝ :=
  let t := scale n*(r-R)
  ((a+b*(r-R))*peak t,b*peak t+(a+b*(r-R))*(slope t*scale n))

theorem deriv_raw (R a b : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x => (raw R a b n x).1) (raw R a b n r).2 r := by
  have q := (hasDerivAt_id' r).sub_const R
  have h := (peak_deriv (scale n*(r-R))).comp (h:=fun x => scale n*(x-R))
    r (q.const_mul (scale n))
  apply (((q.const_mul b).const_add a).mul h).congr_deriv
  simp only [raw,mul_one,Function.comp_apply]

theorem far {R r : ℝ} (a b : ℝ) (n : ℕ) (h : 1 ≤ scale n*|r-R|) :
    raw R a b n r = 0 := by
  have p : 1 ≤ |scale n*(r-R)| := by
    rwa [abs_mul,abs_of_nonneg (show 0 ≤ scale n by unfold scale; positivity)]
  simp [raw,(edge _ p).1,(edge _ p).2]

def bump (R a b : ℝ) (n : ℕ) : jets R := by
  refine ⟨raw R a b n,?_,deriv_raw R a b n,fun r h => ?_⟩
  · unfold raw slope peak cap Shell.cut
    fun_prop
  apply far
  have c : 1 ≤ |r-R| := le_of_not_gt fun k => h
    ⟨by linarith only [(abs_lt.mp k).1],by linarith only [(abs_lt.mp k).2]⟩
  exact one_le_mul_of_one_le_of_one_le (by unfold scale; simp) c

theorem center (R a b : ℝ) (n : ℕ) : (bump R a b n).val R = (a,b) := by
  change raw R a b n R = _
  norm_num [raw,peak,slope,cap,Shell.cut]

theorem shrinks (R a b r : ℝ) (h : r ≠ R) :
    Tendsto (fun n => (bump R a b n).val r) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  have p := abs_pos.mpr (sub_ne_zero.mpr h)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/|r-R|))] with n k
  have y : 1 ≤ scale n*|r-R| := (div_le_iff₀ p).mp (le_trans k (le_add_of_nonneg_right zero_le_one))
  exact (far a b n y).symm

end
end Theory.EventGeometry.Spherical.Radial.Perturb
