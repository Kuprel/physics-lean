import math.FluxFarField
import math.D3ProjectionRate
import math.D3LightSeries
import math.D3SelectionRule

/-!
# Factoring the exact projected transition

The shape factor comes from two classical disk means. Replace the
classical power of the displacement by a q-step ladder at spacing
1/N. The remaining factors are the light norm and a correction
from the top of the column projection sum.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Droplet Filter Topology

def numerator (N k q : ℕ) := Flux.shapeFactor (Flux.cell N) q ^ 2 * scaled N k q
def stepPower (N k q : ℕ) := numerator N k q / q
def tracePower (N k q : ℕ) := numerator N k q / lightSeries q (Flux.cell N)

variable {N k q : ℕ} {K : ℕ → ℕ} {a : ℝ}

theorem dressing_square (N : ℕ) (hq : 0 < q) :
    dressing N q ^ 2 = Flux.shapeFactor (Flux.cell N) q ^ 2 * (1+(N:ℝ)⁻¹)^q := by
  have b : 0 < 1+Flux.cell N := by unfold Flux.cell; positivity
  have e : dressing N q = (1+Flux.cell N)^q * (1-(Flux.cell N/(1+Flux.cell N))^(q-1)) := by
    cases q with
    | zero => omega
    | succ r =>
      rw [dressing,Nat.succ_sub_one,pow_succ,div_pow,mul_sub,mul_sub,mul_one]
      rw [show (1+Flux.cell N)^r * (1+Flux.cell N) *
          (Flux.cell N ^ r/(1+Flux.cell N)^r) = (1+Flux.cell N)*Flux.cell N ^ r by
        have z := pow_ne_zero r b.ne'
        field_simp]
      unfold Flux.cell
      ring
  rw [e,Flux.shapeFactor,mul_pow,mul_pow,← pow_mul (Flux.outer _),Nat.mul_comm q,
    pow_mul,Flux.outer_sq (by unfold Flux.cell; positivity),Flux.cell]
  ring

theorem exact_split (h : k ≤ N) (d : q ≤ k) (u : 2 ≤ q) :
    ‖extremal N k q‖^2 = tracePower N k q * correction N k q := by
  have n : 0 < N := by omega
  rw [squared h d u,strength,dressing_square N (by omega),tracePower,numerator,
    scaled_eq n h,Flux.cell,← light_eq u (d.trans h),mul_div_assoc,
    div_div_div_cancel_right₀ (by positivity : (N:ℝ)^q ≠ 0),correction]
  ring

theorem numerator_limit (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (u : 2 ≤ q) : Tendsto (fun N => numerator N (K N) q) atTop (𝓝 ((1-a)^q)) := by
  simpa only [numerator,one_pow,one_mul] using ((Flux.shape_limit u).pow 2).mul (scaled_limit e q)

theorem series_limit (u : 2 ≤ q) :
    Tendsto (fun N => lightSeries q (Flux.cell N)) atTop (𝓝 (q:ℝ)) := by
  rw [← light_origin u]
  exact ((light_cont q).tendsto _).comp Flux.cell_zero

theorem trace_power_limit (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (u : 2 ≤ q) : Tendsto (fun N => tracePower N (K N) q) atTop (𝓝 ((1-a)^q/q)) :=
  (numerator_limit e u).div (series_limit u) (by positivity)

theorem all_orders (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (p : 0 < a) (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (u : 2 ≤ q) (m : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^m * (‖extremal N (K N) q‖^2 - tracePower N (K N) q))
      atTop (𝓝 0) := by
  have t := (trace_power_limit e u).mul (correction_rate h g p e m q)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [h,g.eventually (eventually_ge_atTop q)] with N hn d
  rw [exact_split hn d u]
  ring

end
end Theory.Giant.Sea.FiniteRank
