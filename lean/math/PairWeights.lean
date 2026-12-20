import math.MarkedShell
import math.TraceMoments

/-!
# The number-dependent weight of the quadratic mode

An occupation list of total charge p with k pairs contains p-2k
units of energy in all other modes. The raising amplitude depends
on both k and that remaining energy.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open TraceBasis
variable {n p : ℕ}

def pair (h : 2 ≤ n) : Mode n := ⟨0,by omega⟩

def next (h : 2 ≤ n) (a : Counts n) := a + oneMode (pair h)

theorem next_charge (h : 2 ≤ n) (a : Counts n) : charge (next h a) = charge a + 2 := by
  rw [next,charge,map_add,← charge,← charge,elementary]
  rfl

theorem next_count (h : 2 ≤ n) (a : Counts n) : next h a (pair h) = a (pair h) + 1 := by
  simp [next,oneMode]

def advance (h : 2 ≤ n) (a : Shell n p) : Shell n (p+2) :=
  ⟨next h a.val, by rw [next_charge,a.property]⟩

theorem advance_injective (h : 2 ≤ n) :
    Function.Injective (advance (p := p) h) := by
  intro a b e
  exact Subtype.ext (add_right_cancel (show a.val + oneMode (pair h) = b.val + oneMode (pair h)
    from congrArg Subtype.val e))

theorem has_parent (h : 2 ≤ n) (a : Shell n (p+2)) :
    a ∈ Set.range (advance (p := p) h) ↔ a.val (pair h) ≠ 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    change next h b.val (pair h) ≠ 0
    rw [next_count]
    omega
  · intro e
    have w : charge (a.val - oneMode (pair h)) + 2 = p+2 :=
      (Finsupp.weight_sub_single_add (w := size) e).trans a.property
    exact ⟨⟨_,Nat.add_right_cancel w⟩,Subtype.ext (Finsupp.sub_add_single_one_cancel e)⟩

theorem marked_empty (h : 2 ≤ n) {a : Shell n p} (ha : a ∈ marked n p) (ne : p ≠ 2) :
    a.val (pair h) = 0 := by
  rcases ha with e|⟨i,e⟩
  · rw [e]; rfl
  · have diff : i ≠ pair h := by
      intro eq
      have q := a.property
      rw [e,eq,elementary] at q
      exact ne q.symm
    rw [e,oneMode,Finsupp.single_eq_of_ne diff.symm]

def step (n p k : ℕ) : ℝ :=
  2 * (k+1 : ℝ) * ((adjointDim n : ℝ) + 2*p - 2*k)

def rate (h : 2 ≤ n) (a : Counts n) := Real.sqrt (step n (charge a) (a (pair h)))

theorem step_base (n p : ℕ) : step n p 0 = 2*(adjointDim n : ℝ) + 4*p := by
  unfold step
  push_cast
  ring

theorem step_succ (n p k : ℕ) :
    step n (p+2) (k+1) = (2*(adjointDim n : ℝ) + 4*((p+2 : ℕ):ℝ)) + step n p k := by
  unfold step
  push_cast
  ring

theorem step_pos (h : 2 ≤ n) (a : Counts n) : 0 < step n (charge a) (a (pair h)) := by
  have le : (a (pair h) : ℝ) ≤ charge a :=
    Nat.cast_le.mpr (Finsupp.le_weight size (by unfold size; omega) a)
  have d : (3:ℝ) ≤ adjointDim n := by exact_mod_cast dim_min h
  exact mul_pos (by positivity) (by linarith)

theorem rate_pos (h : 2 ≤ n) (a : Counts n) : 0 < rate h a :=
  Real.sqrt_pos.mpr (step_pos h a)

theorem rate_sq (h : 2 ≤ n) (a : Shell n p) :
    (rate h a.val : ℂ)^2 = (step n p (a.val (pair h)) : ℂ) := by
  rw [← Complex.ofReal_pow,rate,Real.sq_sqrt (step_pos h a.val).le,a.property]

end
end Theory.MatrixOscillator.PairMode
