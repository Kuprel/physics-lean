import FromAxioms.Thermal

/-!
# Sequential emission with a Schwarzschild area budget

Use units c = k_B = 1. With r packets still inside, the memory has a
basis indexed by words of length r. The mass schedule makes its dimension
exactly the area allowance. Each packet is an energy shell with finitely
many orthogonal labels. The mass drop is a positive scalar on that shell.
-/

namespace FromAxioms.PacketEmission
open Matrix Real
noncomputable section

def mass (G ℏ : ℝ) (q r : ℕ) := √(ℏ * (r * log q) / (4 * π * G))

def capacity (G ℏ M : ℝ) := exp (Scales.area G 1 M / (4 * G * ℏ))

def gap (G ℏ : ℝ) (q r : ℕ) := mass G ℏ q r - mass G ℏ q (r-1)

def temp (G ℏ : ℝ) (q r : ℕ) := Scales.temperature G ℏ 1 1 (mass G ℏ q r)

variable {G ℏ : ℝ} {q : ℕ}

@[simp] theorem mass_zero (G ℏ : ℝ) (q : ℕ) : mass G ℏ q 0 = 0 := by simp [mass]

theorem allowance (hG : 0 < G) (hh : 0 < ℏ) (hq : 1 < q) (r : ℕ) :
    capacity G ℏ (mass G ℏ q r) = (q : ℝ) ^ r := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hl := log_pos hq'
  have hq0 : 0 < (q : ℝ) := by linarith
  unfold capacity Scales.area mass
  rw [sq_sqrt (by positivity)]
  convert exp_log (pow_pos hq0 r) using 2
  rw [log_pow]
  field_simp
  ring

/-- The temperature is evaluated before emission. There is no evaluation
at zero mass and no choice of a separate temperature for a packet. -/
theorem step_laws (hG : 0 < G) (hh : 0 < ℏ) (hq : 1 < q) (r : ℕ) :
    0 < gap G ℏ q (r+1) ∧
    mass G ℏ q (r+1) = gap G ℏ q (r+1) + mass G ℏ q r ∧
    0 < temp G ℏ q (r+1) ∧
    Unruh.kmsTemperature ℏ 1 (2 * π * 1 /
      Unruh.surfaceGravity 1 (2 * G * mass G ℏ q (r+1) / 1 ^ 2)) = temp G ℏ q (r+1) := by
  have hl := log_pos (show 1 < (q : ℝ) by exact_mod_cast hq)
  have hm : 0 < mass G ℏ q (r+1) := by unfold mass; positivity
  refine ⟨?_, by simp [gap], ?_, Unruh.hawking_temperature G ℏ 1 1 _ hG one_pos one_pos hm⟩
  · unfold gap mass
    simp only [Nat.add_sub_cancel, sub_pos]
    apply sqrt_lt_sqrt (by positivity)
    gcongr
    exact Nat.lt_succ_self _
  · unfold temp Scales.temperature
    positivity

variable {B : Type} [Fintype B] [DecidableEq B]

/-- A witness has one isometry per packet. The contraction sums only over
the new interior index. At the end the only remaining word is empty. -/
inductive Emits (G ℏ : ℝ) (B : Type) [Fintype B] [DecidableEq B] :
    (n : ℕ) → (I : Type) → Matrix (Fin n → B) I ℂ → Prop
  | done : mass G ℏ (Fintype.card B) 0 = 0 →
      (Fintype.card (Fin 0 → B) : ℝ) ≤ capacity G ℏ 0 →
      Emits G ℏ B 0 (Fin 0 → B) 1
  | step {n : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {V : Matrix (Fin (n+1) → B) I ℂ}
      (W : Matrix (B × J) I ℂ) (R : Matrix (Fin n → B) J ℂ)
      (iso : Wᴴ * W = 1)
      (cap : (Fintype.card I : ℝ) ≤ capacity G ℏ (mass G ℏ (Fintype.card B) (n+1)))
      (energy : ∀ b j a, W (b,j) a ≠ 0 →
        mass G ℏ (Fintype.card B) (n+1) =
          gap G ℏ (Fintype.card B) (n+1) + mass G ℏ (Fintype.card B) n)
      (rest : Emits G ℏ B n J R)
      (compose : ∀ x a, V x a = ∑ j, W (x 0,j) a * R (Fin.tail x) j) :
      Emits G ℏ B (n+1) I V

private theorem forward (hG : 0 < G) (hh : 0 < ℏ) (hq : 1 < Fintype.card B)
    {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (V : Matrix (Fin (n+1) → B) I ℂ)
    (hV : Vᴴ * V = 1) (hi : Fintype.card I ≤ (Fintype.card B) ^ (n+1))
    (rest : Emits G ℏ B n (Fin n → B) 1) :
    Emits G ℏ B (n+1) I V := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => B)
  refine Emits.step (V.submatrix e id) 1 ?_ ?_ ?_ rest ?_
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, hV]
  · rw [allowance hG hh hq]
    exact_mod_cast hi
  · intro b j a _
    exact (step_laws hG hh hq _).2.1
  · intro x a
    have he : e (x 0, Fin.tail x) = x := e.apply_symm_apply x
    simp [one_apply, he]

/-- Split off the first letter, then forward the remaining letters in order. -/
theorem sequential (hG : 0 < G) (hh : 0 < ℏ) (hq : 1 < Fintype.card B)
    {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (V : Matrix (Fin (n+1) → B) I ℂ)
    (hV : Vᴴ * V = 1) (hi : Fintype.card I ≤ (Fintype.card B) ^ (n+1)) :
    Emits G ℏ B (n+1) I V := by
  apply forward hG hh hq V hV hi
  clear hi hV V
  induction n with
  | zero => exact Emits.done (mass_zero G ℏ _) (by simp [capacity, Scales.area])
  | succ r ih => exact forward hG hh hq 1 (by simp) (by simp) ih

end
end FromAxioms.PacketEmission
