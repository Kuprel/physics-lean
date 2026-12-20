import math.BMNWrapWord
import math.BMNFourShort

/-!
# The wrapped four-letter spectrum from the original exchanges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open ThreeLoop Matrix
variable {u : Line 2}

def total (β δ η z w r t : ℝ) (F : PairState (Site 2)) (x y : Site 2) :=
  t*oneLoop 1 F x y + t^2*twoLoop 1 F x y + t^3*sweep 1 F x y +
    t^4*gauge β δ η z w r F x y

def Spectrum (β δ η z w r t b : ℝ) :=
  ∃ F : PairState (Site 2), CyclicPair F ∧ F ≠ 0 ∧
    ∀ x y, x ≠ y → total β δ η z w r t F x y = b*F x y

def energy (β δ z w r t : ℝ) := energy4 t - 6*coefficient β δ z w r*t^4

theorem total_action (hu : EvenLine u) (β δ η z w r t : ℝ) (x y : Site 2) (h : x ≠ y) :
    total β δ η z w r t (word u) x y =
      word ((energy β δ z w r t/3*(u 0-u 1)) • pattern4) x y := by
  rw [total,ThreeLoop.action (by decide) hu t x y h,action_four hu,
    gauge_action hu _ _ _ _ _ _ _ _ h,word_scale,word_scale,word_scale,energy]
  ring

theorem spectrum (β δ η z w r t b : ℝ) :
    Spectrum β δ η z w r t b ↔ b = 0 ∨ b = energy β δ z w r t := by
  constructor
  · rintro ⟨F,hF,nz,e⟩
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (representation F).mp hF
    have m : (energy β δ z w r t/3*(u 0-u 1)) • pattern4 = b • u := by
      funext i
      have h := Ne.symm (span_ne (Nat.le_of_lt_succ i.isLt))
      have k := e 0 (spanGap 2 i.val) h
      rw [total_action hu _ _ _ _ _ _ _ _ _ h,recover,recover] at k
      exact k
    by_cases h : b = 0
    · exact Or.inl h
    right
    have k : u 0-u 1 ≠ 0 := by
      intro q
      rw [q,mul_zero,zero_smul] at m
      have a := (smul_eq_zero.mp m.symm).resolve_left h
      exact nz (by rw [a,word_zero])
    have a := congrFun m 0
    have c := congrFun m 1
    simp [pattern4] at a c
    apply mul_right_cancel₀ k
    linear_combination c-a
  have test (u : Line 2) (hu : EvenLine u) (nu : u ≠ 0)
      (m : (energy β δ z w r t/3*(u 0-u 1)) • pattern4 = b • u) :
      Spectrum β δ η z w r t b := by
    refine ⟨word u,⟨hu.identical,rotate_word u,fun x => by simp [word,translate,cyclic]⟩,
      fun h => nu (faithful (h.trans (word_zero 2).symm)),?_⟩
    intro x y h
    rw [total_action hu _ _ _ _ _ _ _ _ _ h,m,word_scale]
  rintro (rfl|rfl)
  · exact test (fun _ => 1) (by
      intro p hp
      rw [read_at _ hp,read_at _ (Nat.sub_le _ _)]) (fun q => one_ne_zero (congrFun q 0)) (by simp)
  apply test pattern4 pattern_even (fun q => one_ne_zero (congrFun q 0))
  rw [show pattern4 0 = 1 from rfl,show pattern4 1 = -2 from rfl]
  module

def gaugeCoeff := -2496+576*BES.zetaSum 3-1440*BES.zetaSum 5
def gaugeEnergy (t : ℝ) := energy4 t + gaugeCoeff*t^4

/-- Use the subtraction scheme of (3.8), the physical dressing value,
and the wrapping contribution with its full weight. -/
theorem physical_spectrum (η t b : ℝ) :
    Spectrum FourLoop.dressingValue (-4) η (BES.zetaSum 3) (BES.zetaSum 5) 1 t b ↔
      b = 0 ∨ b = gaugeEnergy t := by
  rw [spectrum]
  have e : energy FourLoop.dressingValue (-4) (BES.zetaSum 3) (BES.zetaSum 5) 1 t =
      gaugeEnergy t := by
    unfold energy FourLoop.dressingValue coefficient gaugeEnergy gaugeCoeff
    ring
  rw [e]

end
end Theory.PlaneWave.Wrapping
