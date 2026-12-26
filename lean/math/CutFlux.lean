import Mathlib
import math.Irreducible

/-!
# Finite field energy and flux through successive cuts

Cauchy–Schwarz on each cut gives a resistance criterion. When the sum
of the reciprocal cut sizes diverges, a finite total squared field
precludes a nonzero limiting flux. The converse is witnessed by a
uniform flow. A quadratic growth law alone therefore gives no such
exclusion. The cuts here are abstract and need not be geometric spheres.
-/

namespace Theory.CutFlux
noncomputable section
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V]
variable {k : ℕ → ℕ} (F : (n : ℕ) → Fin (k n) → V)

def flux (n : ℕ) : V := ∑ i, F n i

def energy (n : ℕ) := ∑ i, ‖F n i‖^2

theorem cut (n : ℕ) : ‖flux F n‖^2 ≤ k n * energy F n := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ (F n)) 2)
  simpa [energy] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (k n) => (1:ℝ)) (fun i => ‖F n i‖)

/-- A nonzero limiting flux forces a summable reciprocal area, even
when the edge contributions have arbitrary signs and directions. -/
theorem necessary {q : V} (hq : q ≠ 0) (h : Tendsto (flux F) atTop (𝓝 q))
    (finite : Summable (energy F)) : Summable (fun n => 1 / (k n : ℝ)) := by
  let d := ‖q‖/2
  have pos : 0 < d := half_pos (norm_pos_iff.mpr hq)
  have v := h.norm.eventually_const_lt (show d < ‖q‖ from half_lt_self (norm_pos_iff.mpr hq))
  apply (finite.div_const (d^2)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [v] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases z : k n = 0
  · simp [z,energy]
  have s : 0 < (k n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  rw [div_le_div_iff₀ s (sq_pos_of_pos pos),one_mul,mul_comm (energy F n)]
  exact le_trans (pow_le_pow_left₀ pos.le hn.le 2) (cut F n)

theorem vanishes {q : V} (thin : ¬ Summable (fun n => 1 / (k n : ℝ)))
    (h : Tendsto (flux F) atTop (𝓝 q)) (finite : Summable (energy F)) :
    q = 0 := by
  by_contra bad
  exact thin (necessary F bad h finite)

/-- Exact sharpness for a fixed total real flux. -/
theorem uniform (h : ∀ n, 0 < k n) (q : ℝ) :
    let G := fun n (_ : Fin (k n)) => q / k n
    (∀ n, flux G n = q) ∧ ∀ n, energy G n = q^2 * (1 / (k n : ℝ)) := by
  intro G
  constructor <;> intro n
  · have hn : (k n : ℝ) ≠ 0 := by exact_mod_cast (h n).ne'
    simp [flux,G]
    field_simp
  · have hn : (k n : ℝ) ≠ 0 := by exact_mod_cast (h n).ne'
    simp only [energy,G,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Real.norm_eq_abs,sq_abs]
    field_simp

/-- An exact criterion. It includes constant-size tubes at one extreme
and cuts growing like the area of a sphere at the other. -/
theorem criterion (h : ∀ n, 0 < k n) :
    (∃ G : (n : ℕ) → Fin (k n) → ℝ, (∀ n, flux G n = 1) ∧ Summable (energy G)) ↔
      Summable (fun n => 1 / (k n : ℝ)) := by
  constructor
  · rintro ⟨G,hG,g⟩
    exact necessary G one_ne_zero (by simp [funext hG]) g
  · intro s
    obtain ⟨u,v⟩ := uniform h 1
    exact ⟨_,u,by rw [funext v]; simpa using s⟩

theorem quadratic :
    ∃ G : (n : ℕ) → Fin ((n+1)^2) → ℝ, (∀ n, flux G n = 1) ∧ Summable (energy G) := by
  apply (criterion (k := fun n => (n+1)^2) (by intro n; positivity)).mpr
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  simpa using h

theorem linear : ¬Summable (fun n : ℕ => 1 / ((n+1:ℕ) : ℝ)) :=
  fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h)


/-- A separating family of probes turns the vanishing flux into a fixed
point statement. The detector and the cuts may depend on the symmetry. -/
theorem fixed {G X Y : Type*} (act : G → X → X) (read : X → Y → V)
    (sep : Function.Injective read)
    (law : ∀ g x y, ∃ k : ℕ → ℕ, ∃ A : (n : ℕ) → Fin (k n) → V,
      (¬ Summable (fun n => 1 / (k n : ℝ))) ∧
      Tendsto (flux A) atTop (𝓝 (read (act g x) y - read x y)) ∧ Summable (energy A)) :
    ∀ g x, act g x = x := by
  intro g x
  apply sep
  funext y
  obtain ⟨k,A,s,v,w⟩ := law g x y
  exact sub_eq_zero.mp (vanishes A s v w)

end
end Theory.CutFlux
