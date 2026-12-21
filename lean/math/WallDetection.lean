import math.WallPersistence

/-!
# Three readings at the width of the detector

Compare two short averages that differ by a multiple of W.
Their difference telescopes into second differences with step W.
Only constants in the derivative bounds enter the loss in score.
-/
namespace Theory.WallDifferences
noncomputable section
set_option autoImplicit false

open Finset

variable {g : ℕ → ℝ} {L W K N : ℕ} {S : ℝ}

theorem transport (g : ℕ → ℝ) (L W j : ℕ) :
    cross g L W 0 - cross g L W (j*W) =
      ∑ r ∈ range j, (cross g W W (r*W)-cross g W W (L+r*W)) := by
  have t (i : ℕ) : ∑ r ∈ range j, cross g W W (i+r*W) = cross g (j*W) W i :=
    across g W W j i
  have t₀ := t 0
  simp only [zero_add] at t₀
  rw [sum_sub_distrib,t₀,t L]
  unfold cross rise
  simp only [zero_add]
  rw [show j*W+W = W+j*W by omega,show L+W+j*W = j*W+W+L by omega,
    show L+j*W = j*W+L by omega,show W+L = L+W by omega]
  ring

theorem detect (w : 0 < W) (s : 0 < S) (k : 0 < K) (n : 0 < N)
    (h : S ≤ 2*cross g 1 W 0)
    (d : ∀ i, |32*rise g 1 i| ≤ N*S)
    (z : ∀ i, |8*(W:ℝ)*(rise g 1 (i+1)-rise g 1 i)| ≤ K*S) :
    ∃ i, (W:ℝ)*S ≤ 16*K*N*|cross g W W i| := by
  let L := W / K + 1
  have a : ∀ i < L, i*K ≤ W := by
    intro i b
    exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b)).trans (Nat.div_mul_le_self _ _)
  have u : (W:ℝ) ≤ L*(K:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ W k).le.trans_eq (Nat.mul_comm K L)
  have j₁ := initial_average w s.le h z a
  obtain ⟨j,j₂,j₃⟩ := small_average n s.le d L W
  by_contra! bad
  let C := 16*(K:ℝ)*N
  have c : 0 < C := by unfold C; positivity
  have e : C*(cross g L W 0-cross g L W (j*W)) ≤ (j:ℝ)*(2*W*S) := by
    rw [transport,Finset.mul_sum]
    calc
      _ ≤ ∑ _ ∈ range j, 2*(W:ℝ)*S := by
        refine sum_le_sum fun r _ => ?_
        rw [mul_sub]
        have t (i : ℕ) : |C*cross g W W i| < (W:ℝ)*S := by
          rw [abs_mul,abs_of_pos c]
          exact bad i
        linarith only [(abs_lt.mp (t (r*W))).2,(abs_lt.mp (t (L+r*W))).1]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have q := mul_le_mul_of_nonneg_left (show (L:ℝ)*S ≤
      8*(cross g L W 0-cross g L W (j*W)) by linarith only [j₁,j₃]) c.le
  have r := mul_le_mul_of_nonneg_right u (show 0 ≤ (N:ℝ)*S by positivity)
  have f : (j:ℝ)*(W*S) < N*(W*S) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast j₂) (by positivity)
  unfold C at e q
  linarith only [e,q,r,f]

def scale (K N : ℕ) : ℝ := 1/(16*(K:ℝ)*N)

theorem scale_pos (k : 0 < K) (n : 0 < N) : 0 < scale K N := by
  unfold scale
  positivity

theorem detect_score {b x : ℝ} (w : 0 < W) (s : 0 < x+b) (k : 0 < K) (n : 0 < N)
    (h : x ≤ 2*cross g 1 W 0 - b)
    (d : ∀ i, |32*rise g 1 i| ≤ N*(x+b))
    (z : ∀ i, |8*(W:ℝ)*(rise g 1 (i+1)-rise g 1 i)| ≤ K*(x+b)) :
    ∃ i r, (W:ℝ)^2*(scale K N ^ 2*x) ≤ 2*r*cross g W W i - r^2*b := by
  obtain ⟨i,q⟩ := detect w s k n (le_sub_iff_add_le.mp h) d z
  let R := scale K N*W
  have p : 0 < R := mul_pos (scale_pos k n) (by positivity)
  have f : R*(x+b) ≤ |cross g W W i| := by
    unfold R scale
    field_simp
    linarith only [q]
  have t := mul_le_mul_of_nonneg_left f p.le
  have m := mul_nonneg p.le (abs_nonneg (cross g W W i))
  rw [show (W:ℝ)^2*(scale K N ^ 2*x) = R^2*x by unfold R; ring]
  rcases le_total 0 (cross g W W i) with u|u
  · rw [abs_of_nonneg u] at t m
    exact ⟨i,R,by linarith only [t,m]⟩
  rw [abs_of_nonpos u] at t m
  exact ⟨i,-R,by linarith only [t,m]⟩

end
end Theory.WallDifferences
