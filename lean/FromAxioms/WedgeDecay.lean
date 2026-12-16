import FromAxioms.WedgeTest

/-!
# Uniform estimates for the two legs of the wedge correlation

Opposite boost factors cancel in each product of derivative estimates.
This gives arbitrarily high polynomial decay uniform in the entire strip,
including arbitrarily large real rapidities.
-/

namespace FromAxioms.WedgeDecay
noncomputable section
open ModularStrip WedgeWave WedgeTest Complex MeasureTheory Set
open scoped Real ComplexConjugate

def cost (f : Test) (v : X) : ℕ → ℝ
  | 0 => size f
  | n+1 => cost (WedgeTest.diff f v) v n

theorem decay (n : ℕ) (v : X) {p : X} (hp : p ∈ cone) {z : ℂ} (hz : z ∈ strip) (f : Test) :
    ‖packet f p z‖ * ‖phase p z v‖ ^ n ≤ cost f v n := by
  induction n generalizing f with
  | zero => simpa [cost] using estimate f hp hz
  | succ n ih =>
    rw [pow_succ',← mul_assoc,← norm_mul,ibp,norm_neg,cost]
    exact ih _

def u : X := ((1,0),0)
def v : X := ((0,1),0)

theorem twist_reciprocal (z : ℂ) : ‖twist (conj z)‖ * ‖twist z‖ = 1 := by
  rw [twist,twist,norm_exp,norm_exp,← Real.exp_add]
  simp [mul_re]

theorem pair_u (p : X) (z : ℂ) :
    ‖phase p (conj z) u‖ * ‖phase p z u‖ = ‖p.1.1‖ ^ 2 := by
  simp [phase,u]
  linear_combination (norm := (ring_nf; simp; ring)) ‖p.1.1‖^2 * twist_reciprocal z

theorem pair_v (p : X) (z : ℂ) :
    ‖phase p (conj z) v‖ * ‖phase p z v‖ = ‖p.1.2‖ ^ 2 := by
  have h : ‖twist (conj z)‖⁻¹ * ‖twist z‖⁻¹ = 1 := by
    rw [← mul_inv,twist_reciprocal,inv_one]
  simp [phase,v]
  linear_combination (norm := (ring_nf; simp; ring)) ‖p.1.2‖^2 * h

def weight (n : ℕ) (p : X) : ℝ :=
  (1 + (‖p.1.1‖^2)^n + (‖p.1.2‖^2)^n)⁻¹

def product (f g : Test) (p : X) (z : ℂ) :=
  conj (packet f p (conj z)) * packet g p z

def budget (f g : Test) (n : ℕ) :=
  size f * size g + cost f u n * cost g u n + cost f v n * cost g v n

theorem majorant (f g : Test) (n : ℕ) {p : X} (hp : p ∈ cone) {z : ℂ} (hz : z ∈ strip) :
    ‖product f g p z‖ ≤ budget f g n * weight n p := by
  have hc : conj z ∈ strip := hz
  have h (d : X) : ‖packet f p (conj z)‖ * ‖packet g p z‖ *
      (‖phase p (conj z) d‖ * ‖phase p z d‖)^n ≤ cost f d n * cost g d n := by
    rw [mul_pow,mul_mul_mul_comm]
    exact mul_le_mul (decay n d hp hc f) (decay n d hp hz g) (by positivity)
      (le_trans (by positivity) (decay n d hp hc f))
  rw [product,norm_mul,norm_conj,weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_add,mul_add,mul_one,← pair_u p z,← pair_v p z]
  exact add_le_add (add_le_add (mul_le_mul (estimate f hp hc) (estimate g hp hz)
    (norm_nonneg _) (size_nonneg f)) (h u)) (h v)

theorem continuous_product (f g : Test) : Continuous (Function.uncurry (product f g)) := by
  have h : Continuous (fun q : X × ℂ => (q.1,conj q.2)) := by fun_prop
  have c := continuous_conj.comp ((packet_cont f).comp h)
  exact c.mul (packet_cont g)

end
end FromAxioms.WedgeDecay
