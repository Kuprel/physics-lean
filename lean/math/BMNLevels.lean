import math.BMNTrial
import math.BMNSpectral

/-!
# An actual eigenvalue in the physical subspace of cyclic words
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix WithLp
abbrev Vectors (J : ℕ) := EuclideanSpace ℝ (Gap J)

variable {J : ℕ}

def physical (J : ℕ) : Submodule ℝ (Vectors J) where
  carrier := {v | EvenLine v.ofLp}
  zero_mem' := by
    change EvenLine (0 : Line J)
    intro p _
    simp [read]
  add_mem' := fun {_ _} hx hy => EvenLine.add hx hy
  smul_mem' := fun c _ h => EvenLine.smul h c

def reduced (J : ℕ) (t : ℝ) : physical J →ₗ[ℝ] physical J :=
  (toEuclideanLin (chain J t)).restrict (fun _ hu => EvenLine.chain hu t)

theorem reduced_symmetric (J : ℕ) (t : ℝ) : (reduced J t).IsSymmetric :=
  (isSymmetric_toEuclideanLin_iff.mpr (chain_symmetric J t)).restrict_invariant _

def Occurs (J : ℕ) (t b : ℝ) :=
  ∃ u : Line J, u ≠ 0 ∧ EvenLine u ∧ chain J t *ᵥ u = b • u

theorem from_reduced {v : physical J} {t b : ℝ}
    (h : v ≠ 0) (d : reduced J t v = b • v) : Occurs J t b := by
  refine ⟨v.val.ofLp,?_,v.property,?_⟩
  · intro hv
    apply h
    apply Subtype.ext
    exact congrArg (toLp 2) hv
  · exact congrArg (fun x : physical J => x.val.ofLp) d

def magnitude (u : Line J) := ‖toLp 2 u‖

theorem magnitude_pos {u : Line J} (h : u ≠ 0) : 0 < magnitude u := by
  apply norm_pos_iff.mpr
  intro e
  exact h (congrArg (fun x : Vectors J => x.ofLp) e)

theorem certificate (hJ : 2 ≤ J) (n : ℕ) (t : ℝ) (h : trial J n t ≠ 0) :
    ∃ b, Occurs J t b ∧ |b-prediction J n t| * magnitude (trial J n t) ≤
      |t|^3*magnitude (defect J n) := by
  let u : physical J := ⟨toLp 2 (trial J n t),trial_even J n t⟩
  have hu : u ≠ 0 := fun z => h (congrArg (fun x : physical J => x.val.ofLp) z)
  obtain ⟨b,v,hv,e,r⟩ := spectral_error (reduced_symmetric J t) hu (prediction J n t)
  refine ⟨b,from_reduced hv e,?_⟩
  change |b-prediction J n t| * magnitude (trial J n t) ≤
    ‖toLp 2 (chain J t *ᵥ trial J n t - prediction J n t • trial J n t)‖ at r
  rw [cubic_residual hJ] at r
  change _ ≤ ‖t^3 • toLp 2 (defect J n)‖ at r
  rw [norm_smul,Real.norm_eq_abs,abs_pow] at r
  exact r


/-- An energy for the local rules on the ring, defined without the
separation matrix or the trial vector. -/
def TraceEnergy (J : ℕ) (t b : ℝ) :=
  ∃ F : PairState (Site J), CyclicPair F ∧ F ≠ 0 ∧
    ∀ x y, x ≠ y → t*oneLoop 1 F x y + t^2*twoLoop 1 F x y = b*F x y

theorem word_scale (u : Line J) (b : ℝ) (x y : Site J) :
    word (b • u) x y = b*word u x y := by
  simp only [word,translate,cyclic,read_scale]
  split <;> simp

theorem word_zero (J : ℕ) : word (0 : Line J) = 0 := by
  funext x y
  simp [word,translate,cyclic,read]

theorem trace_iff (hJ : 2 ≤ J) (t b : ℝ) : TraceEnergy J t b ↔ Occurs J t b := by
  constructor
  · rintro ⟨F,hF,nz,e⟩
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (representation F).mp hF
    refine ⟨u,fun z => nz (by rw [z,word_zero]),hu,?_⟩
    funext i
    have h := Ne.symm (span_ne (Nat.le_of_lt_succ i.isLt))
    have k := e 0 (spanGap J i.val) h
    rw [action_words hJ hu _ _ _ h,recover,recover] at k
    exact k
  · rintro ⟨u,hu,p,q⟩
    refine ⟨word u,⟨p.identical,rotate_word u,fun x => by simp [word,translate,cyclic]⟩,
      fun h => hu (faithful (h.trans (word_zero J).symm)),?_⟩
    intro x y hxy
    rw [action_words hJ p _ _ _ hxy,q,word_scale]

end
end Theory.PlaneWave
