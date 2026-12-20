import math.BMNPerturb

/-!
# An exact cubic residual at finite length
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix
variable {J : ℕ}

/-- The planar anomalous dimension through two loops, with t = λ/(16π²). -/
def chain (J : ℕ) (t : ℝ) := t • first J + t^2 • second J

def trial (J n : ℕ) (t : ℝ) :=
  standing J (angle J n) + t • correction J (angle J n)

def prediction (J n : ℕ) (t : ℝ) :=
  t*eigen (angle J n) + t^2*shift J (angle J n)

def defect (J n : ℕ) :=
  second J *ᵥ correction J (angle J n) - shift J (angle J n) • correction J (angle J n)

theorem chain_symmetric (J : ℕ) (t : ℝ) : (chain J t).IsHermitian := by
  have a : (first J).IsHermitian := (jump_symmetric J 1).smul (star_trivial _)
  have b : (second J).IsHermitian := ((jump_symmetric J 1).smul (star_trivial _)).add
    ((jump_symmetric J 2).smul (star_trivial _))
  exact (a.smul (star_trivial _)).add (b.smul (star_trivial _))

theorem EvenLine.chain {u : Line J} (hu : EvenLine u) (t : ℝ) :
    EvenLine (PlaneWave.chain J t *ᵥ u) := by
  simp only [PlaneWave.chain,first,second,add_mulVec,smul_mulVec]
  exact (((hu.jump 1).smul _).smul _).add
    ((((hu.jump 1).smul _).add ((hu.jump 2).smul _)).smul _)

theorem trial_even (J n : ℕ) (t : ℝ) : EvenLine (trial J n t) :=
  (standing_even _ _).add ((correction_even _ _).smul _)

theorem cubic_residual (hJ : 2 ≤ J) (n : ℕ) (t : ℝ) :
    chain J t *ᵥ trial J n t - prediction J n t • trial J n t =
      t^3 • defect J n := by
  have h := cancellation hJ n
  dsimp only at h
  rw [← eq_sub_iff_add_eq] at h
  unfold chain trial prediction defect
  simp only [add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,length_eigen hJ,h]
  module

theorem action_words (hJ : 2 ≤ J) {u : Line J} (hu : EvenLine u) (t : ℝ)
    (x y : Site J) (hxy : x ≠ y) :
    t*oneLoop 1 (word u) x y + t^2*twoLoop 1 (word u) x y =
      word (chain J t *ᵥ u) x y := by
  obtain ⟨p,hp,h⟩ := gap_exists (sub_ne_zero.mpr (Ne.symm hxy))
  obtain ⟨a,b⟩ := planar hJ hu hp h
  rw [a,b,word,translate,h,at_span _ hp,chain,add_mulVec,
    smul_mulVec,smul_mulVec,read_add,read_scale,read_scale]

end
end Theory.PlaneWave
