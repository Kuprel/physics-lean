import math.AsymptoticDictionary
import math.BoundaryDuality

/-!
# A discrepancy invisible to all inverse powers

Two cyclic systems on the complex line have identical time evolution
and a single real observable. Its values are zero and exp(-N).
Even allowing the word and its length to depend on N, their responses
agree to every inverse power. No dictionary exists at any index.
-/
namespace Theory.CyclicDictionary.Flat
noncomputable section
open Filter Topology Real

def evolve (_ : ℝ) (x : ℂ) := x
def letter (r : ℝ) (_ : Unit) (x : ℂ) := (r : ℂ) * x
def datum (r : ℝ) (v : List (ℝ ⊕ Unit)) := response (act evolve (letter r)) 1 v

theorem flow : Flow evolve := ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem regular (r : ℝ) : Regular 1 evolve (letter r) id where
  total := by
    intro x hx
    simpa [word,RCLike.inner_apply] using hx []
  time := fun _ _ _ => rfl
  observable := by
    intro i x y
    simp [letter,RCLike.inner_apply]
    ring
  continuous := fun _ => continuous_const

theorem source (r : ℝ) : Generates (atTop : Filter ℕ) (fun (_ : Unit) _ => [])
    1 evolve (letter r) (fun _ => 0) := by
  intro s
  simp [evaluate]

theorem identity (r : ℝ) (v : List (ℝ ⊕ Unit)) :
    datum r v = word (act evolve (letter r)) 1 v := by
  simp [datum,response,RCLike.inner_apply]

theorem contract {r : ℝ} (h : 0 ≤ r) (l : r ≤ 1) (v : List (ℝ ⊕ Unit)) :
    ‖datum r v‖ ≤ 1 := by
  rw [identity]
  induction v with
  | nil => simp [word]
  | cons i v ih =>
    cases i with
    | inl t => exact ih
    | inr i =>
      change ‖(r : ℂ) * _‖ ≤ 1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
      exact mul_le_one₀ l (norm_nonneg _) ih

theorem error {r : ℝ} (h : 0 ≤ r) (l : r ≤ 1) (v : List (ℝ ⊕ Unit)) :
    ‖datum r v - datum 0 v‖ ≤ r := by
  rw [identity,identity]
  induction v with
  | nil => simpa [word]
  | cons i v ih =>
    cases i with
    | inl t => exact ih
    | inr i =>
      have hv := contract h l v
      rw [identity] at hv
      simp only [word,act,Sum.elim_inr,letter,Complex.ofReal_zero,zero_mul,sub_zero,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
      exact mul_le_of_le_one_right h hv

theorem all_orders (v : ℕ → List (ℝ ⊕ Unit)) :
    AllOrders (fun n => datum (exp (-(n : ℝ))) (v n)) (fun n => datum 0 (v n)) := by
  intro k
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have t : Tendsto (fun n : ℕ => (n : ℝ)^k * exp (-(n : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^k)]
  exact mul_le_mul_of_nonneg_left
    (error (exp_pos _).le (exp_le_one_iff.mpr (by simp)) _) (by positivity)

theorem obstruction (n : ℕ) (Z W : Unit → ℂ) :
    ¬ Duality 1 1 evolve evolve (letter (exp (-(n : ℝ)))) (letter 0) Z W := by
  intro h
  obtain ⟨T,e⟩ := h.dictionary
  have t := e.responses [Sum.inr ()]
  simp [response,act,word,letter,RCLike.inner_apply] at t

end
end Theory.CyclicDictionary.Flat
