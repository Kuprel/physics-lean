import math.BMNThreeWalls

/-!
# The three-loop operator on cyclic words and the symmetric gap matrix
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Matrix

def Spectrum (J : ℕ) (t b : ℝ) :=
  ∃ F : PairState (Site J), CyclicPair F ∧ F ≠ 0 ∧
    ∀ x y, x ≠ y → t*oneLoop 1 F x y + t^2*twoLoop 1 F x y + t^3*sweep 1 F x y = b*F x y

def matrix (J : ℕ) (t : ℝ) := chain J t + t^3 • third J

def Level (J : ℕ) (t b : ℝ) :=
  ∃ u : Line J, u ≠ 0 ∧ EvenLine u ∧ matrix J t *ᵥ u = b • u

variable {J : ℕ}

theorem symmetric (J : ℕ) (t : ℝ) : (matrix J t).IsHermitian :=
  (chain_symmetric J t).add ((third_symmetric J).smul (star_trivial _))

theorem invariant {u : Line J} (hu : EvenLine u) (t : ℝ) :
    EvenLine (matrix J t *ᵥ u) := by
  rw [matrix,add_mulVec,smul_mulVec]
  exact (hu.chain t).add ((third_even hu).smul _)

theorem word_add (u v : Line J) (x y : Site J) :
    word (u+v) x y = word u x y + word v x y := by
  simp only [word,translate,cyclic,read_add]
  split <;> simp

theorem action (hJ : 2 ≤ J) {u : Line J} (hu : EvenLine u) (t : ℝ)
    (x y : Site J) (h : x ≠ y) :
    t*oneLoop 1 (word u) x y + t^2*twoLoop 1 (word u) x y +
      t^3*sweep 1 (word u) x y = word (matrix J t *ᵥ u) x y := by
  rw [action_words hJ hu _ _ _ h,third_action hJ hu x y h,matrix,add_mulVec,
    smul_mulVec,word_add,word_scale]

theorem spectrum_iff (hJ : 2 ≤ J) (t b : ℝ) : Spectrum J t b ↔ Level J t b := by
  constructor
  · rintro ⟨F,hF,nz,e⟩
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (representation F).mp hF
    refine ⟨u,fun z => nz (by rw [z,word_zero]),hu,?_⟩
    funext i
    have h := Ne.symm (span_ne (Nat.le_of_lt_succ i.isLt))
    have k := e 0 (spanGap J i.val) h
    rw [action hJ hu _ _ _ h,recover,recover] at k
    exact k
  rintro ⟨u,hu,p,q⟩
  refine ⟨word u,⟨p.identical,rotate_word u,fun x => by simp [word,translate,cyclic]⟩,
    fun h => hu (faithful (h.trans (word_zero J).symm)),?_⟩
  intro x y hxy
  rw [action hJ p _ _ _ hxy,q,word_scale]

def Actual (J : ℕ) (g e : ℝ) := Spectrum J (factor J*g) e

end
end Theory.PlaneWave.ThreeLoop
