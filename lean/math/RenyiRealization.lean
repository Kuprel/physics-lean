import math.RenyiBinary
import math.RenyiPair

/-!
# Two-outcome attainability and exact overlap range

The normalized probabilities are strictly positive. At fixed
affinity, every overlap pair compressed to its geometric mean has
a two-outcome model.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}
variable {W P Q : ι → ℝ} {α : ℝ}

namespace Profile

theorem same {D E : Profile ι} (h : D.weight = E.weight) (k : D.score = E.score) : D = E := by
  cases D
  cases E
  simp_all

variable (D : Profile ι)
def left (i : ι) := D.weight i * exp (D.score i)
def right (i : ι) := D.weight i * exp (-D.score i)

theorem pair (k : ∀ i, 0 < D.weight i) : Pair (fun _ => 1) D.left D.right where
  nn _ := zero_le_one
  left i := mul_pos (k i) (exp_pos _)
  right i := mul_pos (k i) (exp_pos _)
  ptotal := by simpa only [left,value,one_mul] using D.plus
  qtotal := by simpa only [right,value,neg_one_mul,one_mul] using D.minus

theorem recover (k : ∀ i, 0 < D.weight i) : (D.pair k).profile = D := by
  have x (i : ι) : log (D.left i) = log (D.weight i) + D.score i := by
    rw [left,log_mul (k i).ne' (exp_pos _).ne',log_exp]
  have y (i : ι) : log (D.right i) = log (D.weight i) + -D.score i := by
    rw [right,log_mul (k i).ne' (exp_pos _).ne',log_exp]
  have m : mid (fun _ => 1) D.left D.right = D.weight := by
    funext i
    rw [mid,x,y,one_mul,show (log (D.weight i) + D.score i +
      (log (D.weight i) + -D.score i))/2 = log (D.weight i) by ring,exp_log (k i)]
  have d : diff D.left D.right = D.score := by
    funext i
    rw [diff,x,y]
    ring
  exact Profile.same m d

end Profile

def feasible (α f v : ℝ) :=
  ∃ P Q : Fin 2 → ℝ, Pair (fun _ => 1) P Q ∧
    affinity (fun _ => 1) P Q = f ∧ paired (fun _ => 1) P Q α = v

theorem exact_range (p : 0 < |2*α-1|) (q : |2*α-1| ≠ 1) (u : 0 < f) :
    feasible α f v ↔ window |2*α-1| f v := by
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩
    exact h.necessary p q
  intro h
  obtain ⟨D,k,e,l⟩ := (profile_iff p q u).mpr h
  refine ⟨_,_,D.pair k,?_,?_⟩
  · rw [← (D.pair k).affinity_eq,D.recover k,e]
  rw [← (D.pair k).geom_eq,D.recover k,l]

theorem compress (h : Pair W P Q) (p : 0 < |2*α-1|) (q : |2*α-1| ≠ 1) :
    feasible α (affinity W P Q) (paired W P Q α) :=
  (exact_range p q (h.profile.affinity_pos.trans_eq h.affinity_eq)).mpr (h.necessary p q)

end
end Theory.RenyiRange
