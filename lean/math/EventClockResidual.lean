import math.EventPairTolerance
import math.EventReadingTolerance

/-!
# Uncertainty in the clock tables, including imperfect central fits

The proposed rotation and force need satisfy neither reconstruction
equation exactly. Charge both residuals to the budget. The log error
may also have an unrestricted offset per row, since only differences
from the reference column enter the transfer.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Real
open scoped Matrix.Norms.Operator

variable {m : ℕ} {p q : Record m} {ε s r e : ℝ} {W V K L : Screen m}

def RowError (ε : ℝ) (p q : Record m) :=
  ∃ offset : Label m → ℝ, ∀ i j, |log (entry p i j)-log (entry q i j)-offset i| ≤ ε

theorem LogError.row (h : LogError ε p q) : RowError ε p q :=
  ⟨fun _ => 0,fun i j => by simpa using h i j⟩

theorem RowError.blocks (h : RowError ε p q) (a : 0 ≤ ε) :
    Close p q (m*(ε/π)) := by
  obtain ⟨f,hf⟩ := h
  have bound (i j : Label m) : |(response p - response q) i j| ≤ ε/π := by
    rw [Matrix.sub_apply,response_eq,response_eq,← mul_sub,abs_mul,
      show |sign j| = 1 by cases j <;> simp [sign],one_mul]
    have b := abs_le.mp (hf i none)
    have c := abs_le.mp (hf i (some j))
    simp only [Relational.cost,abs_le]
    constructor <;> field_simp <;> linarith
  refine ⟨norm_bound _ (by positivity) ?_,norm_bound _ (by positivity) ?_,
    norm_bound _ (by positivity) ?_,norm_bound _ (by positivity) ?_⟩
  · exact fun i j => bound (.inl i) (.inl j)
  · exact fun i j => bound (.inl i) (.inr j)
  · exact fun i j => bound (.inr i) (.inl j)
  · exact fun i j => bound (.inr i) (.inr j)

def spinResidual (p : Record m) (W : Screen m) :=
  p.1.B * W - W * p.1.B - (p.2.B-p.1.A)

def tideResidual (p : Record m) (W K : Screen m) :=
  p.1.B * K - (p.1.A*W - W*p.1.A - p.2.A)

def spinBudget (p : Record m) (W : Screen m) (s e : ℝ) :=
  (‖spinResidual p W‖ + 2*e*(1+‖W‖))/(s-2*e)

def tideBudget (p : Record m) (W K : Screen m) (s r e : ℝ) :=
  (‖tideResidual p W K‖ + 2*(‖p.1.A‖+e)*spinBudget p W s e +
    e*(2*‖W‖+1+‖K‖))/(r-e)

theorem Close.spin_bound (c : Close p q e) (a : Wᵀ = -W) (b : Solves q V)
    (g : Gap p.1.B s) (k : 2*e < s) :
    ‖W-V‖ ≤ spinBudget p W s e := by
  have ep := (norm_nonneg _).trans c.A
  have l := g (W-V) (by rw [transpose_sub,a,b.1]; abel)
  have h : p.1.B*(W-V)-(W-V)*p.1.B = spinResidual p W +
      (((p.2.B-q.2.B) - (p.1.A-q.1.A)) - ((p.1.B-q.1.B)*V-V*(p.1.B-q.1.B))) := by
    rw [spinResidual,show (p.2.B-q.2.B) - (p.1.A-q.1.A) =
      (p.2.B-p.1.A) - (q.2.B-q.1.A) by abel,b.2]
    noncomm_ring
  rw [h] at l
  have u := l.trans ((norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add c.D c.A)) (comm_norm _ _)))))
  have m := mul_le_mul_of_nonneg_right c.B (norm_nonneg V)
  have z : ‖V‖ ≤ ‖W‖ + ‖W-V‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le W (W-V)
  rw [spinBudget,le_div_iff₀ (sub_pos.mpr k)]
  linarith only [u,m,mul_le_mul_of_nonneg_left z ep]

theorem Close.tide_bound (c : Close p q e) (a : Wᵀ = -W) (b : Solves q V)
    (v : q.1.B*L = q.1.A*V-V*q.1.A-q.2.A)
    (g : Gap p.1.B s) (f : Gain p.1.B r) (k : 2*e < s) (j : e < r) :
    ‖K-L‖ ≤ tideBudget p W K s r e := by
  have ep := (norm_nonneg _).trans c.A
  have h : p.1.B*(K-L) = tideResidual p W K +
      ((p.1.A*(W-V)-(W-V)*p.1.A) + ((p.1.A-q.1.A)*V-V*(p.1.A-q.1.A)) -
      (p.2.A-q.2.A) - (p.1.B-q.1.B)*L) := by
    rw [tideResidual,sub_mul _ _ L,v]
    noncomm_ring
  have t := f (K-L)
  rw [h] at t
  have y := t.trans ((norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (comm_norm _ _) (comm_norm _ _))) c.C))
      (norm_mul_le _ _)))))
  have n (X Y : Screen m) : ‖Y‖ ≤ ‖X‖ + ‖X-Y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le X (X-Y)
  rw [tideBudget,le_div_iff₀ (sub_pos.mpr j)]
  have f1 := mul_le_mul c.A (n W V) (norm_nonneg _) ep
  have f2 := mul_le_mul c.B (n K L) (norm_nonneg _) ep
  have f3 := mul_le_mul_of_nonneg_left (c.spin_bound a b g k) (show 0 ≤ ‖p.1.A‖ + e by positivity)
  linarith only [f1,f2,f3,y]

end
end Theory.JacobiEvolution.Coupled.Full
