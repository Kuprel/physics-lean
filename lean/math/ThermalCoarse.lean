import math.ThermalExample
import math.ThermalEmergence

/-!
# What can be reconstructed from the stationary geometry?

On a definite occupation state the constant chiral stresses are
the two cylinder energies. In the fixed chart their metric determines
these two numbers. It forgets which copy carries a given excitation.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open AdSCylinder Real

variable {n : ℕ} {L G : ℝ}

def stationary (hL : L ≠ 0) (G : ℝ) (u : System n) :=
  constantSolution hL (4*G/L * minus n u) (4*G/L * plus n u)

theorem generated (hL : L ≠ 0) (G : ℝ) (u : System n) {d e : ℕ}
    (i : Fin d) (j : Fin e) :
    Wave.eigen hL G u i j = stationary hL G (Wave.active u i.val j.val) := by
  rw [Wave.eigen,Wave.pure,stationary,(Wave.active_energy u _ _).1,
    (Wave.active_energy u _ _).2]

theorem stationary_iff (hL : L ≠ 0) (hG : G ≠ 0) (u v : System n) :
    metricTensor (stationary hL G u) = metricTensor (stationary hL G v) ↔
    plus n u = plus n v ∧ minus n u = minus n v := by
  constructor
  · intro f
    have h := metric_injective hL f
    have k := congrArg (fun s => stressTensor s (Circle.exp 0,0)) h
    simp only [stationary,constant_stress] at k
    have a := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) k
    have b := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) k
    dsimp at a b
    have r : 4*G/L ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hG) hL
    constructor <;> apply mul_left_cancel₀ r <;> linarith
  rintro ⟨x,y⟩
  rw [stationary,stationary,x,y]

namespace Orbit

def exchanged (s : ℕ) :=
  Wave.active (Wave.active (ThermalCircle.empty 46) (4*s^2) (s^2)) 0 0

theorem different (s : ℕ) (hs : 0 < s) : incoming s ≠ exchanged s := by
  intro h
  have a := congrArg ThermalCircle.left (congrFun h 0)
  simp only [incoming,member,exchanged,Wave.active,Fin.cons_zero,left,Wave.pairMode,
    side,energy,Finset.sum_singleton,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero] at a
  linarith [show (0:ℝ) < s^2 by positivity]

theorem match_pair (s : ℕ) :
    plus 48 (incoming s) = plus 48 (exchanged s) ∧ minus 48 (incoming s) = minus 48 (exchanged s) := by
  simp only [incoming,member,exchanged,rest,plus,minus,Wave.active,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  constructor <;> ring

theorem indistinguishable (s : ℕ) (hs : 0 < s) :
    incoming s ∈ arrangements s ∧ exchanged s ∈ arrangements s ∧ incoming s ≠ exchanged s ∧
    metricTensor (geometry (4*s^2) (s^2)) =
      metricTensor (stationary (by norm_num : (16:ℝ) ≠ 0) 1 (exchanged s)) := by
  obtain ⟨h,g⟩ := match_pair s
  refine ⟨centered s,?_,different s hs,?_⟩
  · have a := centered s
    rw [arrangements,window,Set.mem_ofPred_eq] at a ⊢
    simpa only [← h,← g] using a
  rw [geometry,generated,stationary_iff _ one_ne_zero]
  exact match_pair s

end Orbit
end
end Theory.ThermalCircle
