import math.ScatteringResponse
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Composing compact interactions with ordered supports

A time cut converts a sum of two interactions to a product of outgoing
maps. The generators need only be continuous on each vector. In
particular the inserted source need not be self-adjoint.
-/
namespace Theory
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open SchrodingerMath.Series

namespace SchrodingerMath.Series
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℂ] E} {a b : ℝ}

/-- Changes outside the interval do not affect the endpoint. -/
theorem same_segment (ha : Regular A) (hb : Regular B) (hab : a ≤ b)
    (he : EqOn A B (Icc a b)) (t u : ℝ) (x y : E)
    (hi : solution A t x a = solution B u y a) :
    solution A t x b = solution B u y b := by
  obtain ⟨C,_,hC⟩ := ha.bounded (isCompact_Icc (a := a) (b := b))
  have k (s : ℝ) (hs : s ∈ Ico a b) : ‖A s‖ ≤ (C.toNNReal : ℝ) :=
    (hC s (Ico_subset_Icc_self hs)).trans (Real.le_coe_toNNReal _)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun s => A s) (s := fun _ => univ)
    (K := C.toNNReal) (fun s hs =>
      ((A s).lipschitzWith.weaken (by exact_mod_cast k s hs)).lipschitzOnWith)
    (fun s _ => (rate t x ha s).continuousAt.continuousWithinAt)
    (fun s _ => (rate t x ha s).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun s _ => (rate u y hb s).continuousAt.continuousWithinAt) ?_
    (fun _ _ => mem_univ _) hi (right_mem_Icc.mpr hab)
  intro s hs
  rw [he (Ico_subset_Icc_self hs)]
  exact (rate u y hb s).hasDerivWithinAt

theorem ordered (ha : Regular A) (hb : Regular B) {c : ℝ} (ac : a ≤ c) (cb : c ≤ b)
    (l : ∀ t, c ≤ t → A t = 0) (r : ∀ t, t ≤ c → B t = 0) (x : E) :
    solution (A+B) a x b = solution B a (solution A a x b) b := by
  have hab : Regular (A+B) := fun v => (ha v).add (hb v)
  have h₁ : solution (A+B) a x c = solution A a x c :=
    same_segment hab ha ac (fun t ht => by simp [r t ht.2]) a a x x
      (by rw [initial _ _ hab, initial _ _ ha])
  have h₂ : solution A a x c = solution A a x b := by
    have off : ∀ t ∈ uIcc c b, A t = 0 := by
      rw [uIcc_of_le cb]
      exact fun t ht => l t ht.1
    simp only [solution, term_stop ha off]
  have h₃ (v : E) : solution B a v c = v := by
    have off : ∀ t ∈ uIcc a c, B t = 0 := by
      rw [uIcc_of_le ac]
      exact fun t ht => r t ht.2
    exact (show solution B a v c = solution B c v c by
      simp only [solution, term_start hb off]).trans (initial _ _ hb)
  apply same_segment hab hb cb (fun t ht => by simp [l t ht.1])
  rw [h₁,h₂,h₃]

end SchrodingerMath.Series

namespace ScatteringResponse
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Stone.Flow H) {V W : ℝ → H →L[ℂ] H}

theorem ordered_out (hv : Regular V) (hw : Regular W) {c : ℝ}
    (l : ∀ t, c ≤ t → V t = 0) (r : ∀ t, t ≤ c → W t = 0)
    {R S : ℝ} (a : ∀ t, R ≤ |t| → V t = 0) (b : ∀ t, S ≤ |t| → W t = 0) (x : H) :
    out F (V+W) x = out F W (out F V x) := by
  let T := max |c| (max R S)
  have hc : |c| ≤ T := le_max_left _ _
  have u := fun t (ht : T ≤ |t|) => a t
    ((le_max_left R S).trans ((le_max_right |c| _).trans ht))
  have v := fun t (ht : T ≤ |t|) => b t
    ((le_max_right R S).trans ((le_max_right |c| _).trans ht))
  have w : Regular (V+W) := fun y => (hv y).add (hw y)
  have e : pulse F (V+W) = pulse F V + pulse F W := by
    ext t y
    simp [pulse_apply, map_add, smul_add]
  rw [at_radius F _ w (R := T) (fun t ht => by simp [u t ht,v t ht]),
    at_radius F _ hv u, at_radius F _ hw v, evolve, e]
  apply ordered (regular F V hv) (regular F W hw) (abs_le.mp hc).1 (abs_le.mp hc).2
  · intro t ht
    ext y
    simp [pulse_apply,l t ht]
  · intro t ht
    ext y
    simp [pulse_apply,r t ht]

end ScatteringResponse
end
end Theory
