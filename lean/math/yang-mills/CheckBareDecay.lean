import CheckBareLayers

/-!
# Exponential attenuation at distances beyond the bare coupling

A full time plane can be the source. All constants are independent
of the lattice side and the inverse coupling.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

open WilsonResampling
variable {k : ℕ}

open Real

theorem enough_layers {R n : ℕ} (z : 0 < R) (l : R ≤ n) :
    (n : ℝ) ≤ 2*R*((n/R : ℕ) : ℝ) := by
  have q := Nat.mod_add_div n R
  have d := Nat.mod_lt n z
  have e := Nat.mul_le_mul_left R (Nat.one_le_div_iff z |>.mpr l)
  have t : n ≤ 2*R*(n/R) := by rw [mul_assoc]; omega
  exact_mod_cast t

theorem attenuation_exp (c : Side) {R : ℕ} (r : 0 < R) {η β : ℝ}
    (p : 0 < η) (q : η ≤ 1) (b : 1 ≤ β) {n : ℕ} (l : R ≤ n) :
    factor (board c) R (η/β) ^ (n/R) ≤
      exp (-((1/9)^R * η / (2*R)) * n / β) := by
  have z := zero_lt_one.trans_le b
  have f := factor_range (board c) R (η:=η/β) (by positivity)
    (div_le_one_of_le₀ (q.trans b) z.le)
  have j : factor (board c) R (η/β) ≤ exp (-((1/9)^R*(η/β))) := by
    rw [factor,chance,sub_eq_add_neg,add_comm]
    exact add_one_le_exp _
  apply (pow_le_pow_left₀ f.1 j (n/R)).trans
  rw [← exp_natCast_mul,exp_le_exp]
  have g := mul_le_mul_of_nonneg_left (enough_layers r l)
    (show 0 ≤ (1/9:ℝ)^R * η / (2*R) / β by positivity)
  have y : (0:ℝ) < R := by positivity
  field_simp at g ⊢
  linarith only [g]

theorem bare_decay (s : G.Simple) :
    ∃ R : ℕ, 0 < R ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (c : Side), 4 ∣ c.val → R ≤ c.val → ∀ β : ℝ, 1 ≤ β →
        ∀ f : Site c → C(Config G c,G.Color),
        (∀ x U, ‖f x U‖ ≤ 1) → (∀ x, 0 < height x → ∀ U, f x U = 0) →
        ∀ (n : ℕ) (x : Site c), R ≤ height x →
          (rawState G c β).mean (fieldNorm f (smooth_color G _) n x) ≤
            exp (-a * height x / β) := by
  obtain ⟨R,r,η,p,q,t⟩ := bare_layers s
  refine ⟨R,r,(1/9)^R * η / (2*R),by positivity,?_⟩
  intro c h d β b f w e n x j
  obtain ⟨δ,⟨L⟩,a⟩ := t c h d β b
  have z := zero_lt_one.trans_le b
  exact (Layers.attenuation f (smooth_color G _) L (slow_height _) r le_rfl
    (by positivity) (div_le_one_of_le₀ (q.trans b) z.le) a w e n (height x / R) x
    (Nat.div_mul_le_self _ _)).trans (attenuation_exp c r p q b j)

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.attenuation_exp
#print axioms WilsonPublicCheck.Blocking.bare_decay
