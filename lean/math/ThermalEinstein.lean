import math.ThermalDispersion
import math.ThermalMetric

/-!
# Which diagonal quantum clocks are compatible with the Einstein equation?

Hold the local detector, the other chirality and the cylinder units fixed.
Every normalized packet is realizable by a periodic vacuum Einstein metric
in the given gauge exactly when all differences of frequencies are correct.
A common shift of the Hamiltonian drops out of the kernel.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open AdSCylinder

variable {d e : ℕ} {L G : ℝ}

def altered (H : Fin e → ℝ) (L G z w : ℝ) (a : Vector d) (b : Vector e) : Record :=
  fun t x => (4*G/L * stress w (run H t b) x,4*G/L * stress z (evolve z t a) (-x))

def fits (H : Fin e → ℝ) (L G z w : ℝ) (a : Vector d) :=
  ∀ b : Vector e, normSq b = 1 → ∃! s : Global L, reads s (altered H L G z w a b)

theorem necessary (hL : L ≠ 0) (hG : G ≠ 0) (H : Fin e → ℝ) (z w : ℝ)
    (a : Vector d) {i j : Fin e} (h : i ≠ j) {s : Global L}
    (f : reads s (altered H L G z w a (clock i j))) :
    H j - H i = frequency j.val - frequency i.val := by
  apply signed_gap h H w
  intro t
  have p := congrArg Prod.fst (measured_law hL f t 0)
  simp only [altered,run_zero,add_zero] at p
  exact mul_left_cancel₀ (div_ne_zero (mul_ne_zero (by norm_num) hG) hL) p

theorem common_phase (u z t x : ℝ) (v : Vector e) :
    stress z (evolve u t v) x = stress z v (t+x) := by
  have h := transport u t v x
  rw [stress,stress] at h
  rw [stress,stress,add_left_cancel h]

theorem consistency (hL : L ≠ 0) (hG : G ≠ 0)
    (H : Fin e → ℝ) (z w : ℝ) (a : Vector d) :
    fits H L G z w a ↔ ∃ u : ℝ, ∀ j, H j = u + frequency j.val := by
  constructor
  · intro f
    by_cases empty : e = 0
    · subst e
      exact ⟨0,fun j => Fin.elim0 j⟩
    let i : Fin e := ⟨0,by omega⟩
    refine ⟨H i - frequency i.val,fun j => ?_⟩
    by_cases h : i = j
    · rw [← h,sub_add_cancel]
    obtain ⟨s,b,_⟩ := f _ (clock_norm h)
    linarith [necessary hL hG H z w a h b]
  rintro ⟨u,hu⟩ b _
  have p : altered H L G z w a b = observation L G z w a b := by
    have r (t : ℝ) : run H t b = evolve u t b := by
      funext j
      rw [run,evolve,hu]
    funext t x
    rw [altered,observation,r,common_phase,transport w]
  rw [p]
  exact reconstruct hL G z w a b

theorem quadratic_fails (hL : L ≠ 0) (hG : G ≠ 0) (z w : ℝ) (a : Vector d) :
    normSq (clock (1:Fin 3) 2) = 1 ∧
    ¬ ∃ s : Global L, reads s (altered (fun i => (i.val:ℝ)^2) L G z w a
      (clock (1:Fin 3) 2)) := by
  refine ⟨clock_norm (by decide),?_⟩
  rintro ⟨s,t⟩
  have n := necessary hL hG (fun i : Fin 3 => (i.val:ℝ)^2) z w a
    (by decide : (1:Fin 3) ≠ 2) t
  norm_num [frequency] at n

end
end Theory.ThermalCircle.Wave
