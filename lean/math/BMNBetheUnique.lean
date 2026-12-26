import math.BMNBetheIncreasing

/-!
# The unique finite-charge root and strict energy separation
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set

variable {J n : ℕ} {d e g x y w : ℝ}

theorem Solution.zero (h : Solution J n g d x) (hg : 0 ≤ g) : test J n g d x = 0 := by
  have k : x ∈ Ioo 0 (π/2) := ⟨h.pos,h.small⟩
  rw [test_eq _ _ _ hg k,(solution_iff _ _ _ hg k).mp h,zero_div]

theorem unique_solution (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    ∃! x, Solution J n g d x := by
  obtain ⟨x,s⟩ := finite_solution hg hd.1 hn h
  refine ⟨x,s,?_⟩
  intro y u
  exact (increasing hn h hg hd).injOn ⟨u.pos,u.small⟩ ⟨s.pos,s.small⟩
    ((u.zero hg).trans (s.zero hg).symm)

open Classical in
/-- The value outside the proved domain is immaterial. -/
def root (J n : ℕ) (g d : ℝ) :=
  if h : ∃ x, Solution J n g d x then h.choose else 0

def level (J n : ℕ) (g d : ℝ) := energy J g (root J n g d)

theorem root_solves (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    Solution J n g d (root J n g d) := by
  have k := (unique_solution hn h hg hd).exists
  rw [root,dite_eq_left k]
  exact k.choose_spec

theorem Solution.eq_root (s : Solution J n g d x)
    (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) :
    x = root J n g d := (unique_solution hn h hg hd).unique s (root_solves hn h hg hd)

theorem dressing_neg (hx : x ∈ Ioo 0 (π/2)) (hw : 1 < w) : dressing x w < 0 := by
  have a : alpha x w < x := lt_of_lt_of_eq (arctan_lt_arctan_iff.mpr
    (div_lt_self (positive_tan hx) hw)) (arctan_tan (in_strip hx).1 hx.2)
  have hp := zero_lt_one.trans hw
  have hc := cos_pos_of_mem_Ioo (in_strip hx)
  have hs := positive_sin hx
  have hr : 0 < rapidity x w := div_pos (by positivity) hs
  have b := (alpha_interval hx hw.le).1
  have l := (log_cos_strict b.le hx.2 a).2
  have k : rapidity x w*tan (alpha x w) = 1 := by
    rw [alpha,tan_arctan,rapidity,tan_eq_sin_div_cos]
    field_simp
  rw [closed_form hx hp,axis]
  linear_combination 2*rapidity x w*l - 2*(x-alpha x w)*k

theorem freq_gt (hJ : 0 < J) (hg : 0 < g) (hx : x ∈ Ioo 0 (π/2)) : 1 < freq J g x := by
  have hs := positive_sin hx
  have a : 0 < g*band J x := by unfold band waveNumber; positivity
  rw [freq,← sqrt_one,Real.sqrt_lt_sqrt_iff (by norm_num),sqrt_one]
  linarith

theorem root_strict (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 < g)
    (hd : d ∈ Icc 0 1) (he : e ∈ Icc 0 1) (k : d < e) :
    root J n g e < root J n g d := by
  have a := root_solves hn h hg.le hd
  have b := root_solves hn h hg.le he
  have hx : root J n g d ∈ Ioo 0 (π/2) := ⟨a.pos,a.small⟩
  apply (increasing hn h hg.le he).lt_iff_lt ⟨b.pos,b.small⟩ hx |>.mp
  rw [b.zero hg.le,test_eq _ _ _ hg.le hx]
  apply div_pos _ (cos_pos_of_mem_Ioo (in_strip hx))
  have p := dressing_neg hx (freq_gt (show 0 < J by omega) hg hx)
  rw [residual_eq _ _ _ hg.le hx]
  have q := a.branch
  unfold Branch at q
  unfold phaseSize alpha
  linarith [mul_lt_mul_of_neg_right k p]

theorem level_strict (hn : 0 < n) (h : 2*n ≤ J) (hg : 0 < g)
    (hd : d ∈ Icc 0 1) (he : e ∈ Icc 0 1) (k : d < e) :
    level J n g e < level J n g d := by
  have a := root_solves hn h hg.le hd
  have b := root_solves hn h hg.le he
  have l := sin_lt_sin_of_lt_of_le_pi_div_two b.in_range.1.le a.small.le
    (root_strict hn h hg hd he k)
  have s := b.sin_pos
  have p : 0 < J := by omega
  unfold level energy freq band waveNumber
  gcongr

end
end Theory.PlaneWave.Bethe
