import math.AdSVacuumEnergy

/-!
# Matched Euclidean action of the two nonrotating AdS₃ saddles

With f = (r²+d)/L² the line element is f dτ² + dr²/f + r² dφ².
The lower endpoint is smooth, not an inner wall. The outer torus
has angular period 2π and proper Euclidean time length β√f.
-/
namespace Theory.BTZAction
open Real Filter Topology BTZ
noncomputable section

def f (L d r : ℝ) := (r^2+d)/L^2
def period (L d R β : ℝ) := β * √(f L d R)

/-- The same proper time circumference fixes the thermal AdS period. -/
def matched (L p R β : ℝ) := period L (-p^2) R β / √(f L (L^2) R)

/-- Einstein–Hilbert volume term with R_scalar = -6/L² and Λ = -1/L². -/
def bulk (L G a R β : ℝ) :=
  -(β * (2*π)) / (16*π*G) *
    ∫ r in a..R, ((-6/L^2) - 2*(-1/L^2)) * r

/-- √h K = √f ∂ᵣ(r √f) for the outward unit normal. -/
def boundary (L d R : ℝ) :=
  √(f L d R) * deriv (fun r => r * √(f L d r)) R

def action (ct : ℝ → ℝ → ℝ) (L G a d R β : ℝ) :=
  bulk L G a R β - β * (2*π)/(8*π*G) * boundary L d R +
    ct R (period L d R β)

def difference (ct : ℝ → ℝ → ℝ) (L G p β R : ℝ) :=
  action ct L G p (-p^2) R β - action ct L G 0 (L^2) R (matched L p R β)

variable {L G p R T : ℝ}

theorem torus (hL : 0 < L) (p R β : ℝ) :
    period L (L^2) R (matched L p R β) = period L (-p^2) R β := by
  have h : 0 < f L (L^2) R := by unfold f; positivity
  rw [period, matched,div_mul_cancel₀ _ (by positivity)]

theorem volume (hL : 0 < L) (hG : 0 < G) (a R β : ℝ) :
    bulk L G a R β = β * (R^2-a^2)/(4*G*L^2) := by
  rw [bulk,intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

theorem outer (L d R : ℝ) (hp : 0 < f L d R) :
    boundary L d R = f L d R + R^2/L^2 := by
  have hr : HasDerivAt (f L d) (2*R/L^2) R := by
    simpa using! ((((hasDerivAt_id' R).pow 2).add_const d).div_const (L^2))
  rw [boundary,((hasDerivAt_id' R).fun_mul (hr.sqrt hp.ne')).deriv, one_mul, mul_add,
    ← sq, sq_sqrt hp.le]
  congr 1
  field_simp

theorem evaluated (hL : 0 < L) (hG : 0 < G) (ct : ℝ → ℝ → ℝ) (a d R β : ℝ)
    (hp : 0 < f L d R) :
    action ct L G a d R β = -β * (R^2+a^2+d)/(4*G*L^2) +
      ct R (period L d R β) := by
  rw [action,volume hL hG,outer _ _ _ hp,f]
  field_simp
  ring

/-- An arbitrary common intrinsic counterterm cancels at *finite* cutoff. -/
theorem cancel (hL : 0 < L) (hG : 0 < G) (hp : 0 < p) (hr : p < R)
    (β : ℝ) (ct : ℝ → ℝ → ℝ) :
    difference ct L G p β R =
      β/(4*G*L^2) * (√((R^2-p^2)*(R^2+L^2)) - R^2) := by
  have h : 0 < R^2-p^2 := by nlinarith
  have hb : 0 < f L (-p^2) R := div_pos h (by positivity)
  have ha : 0 < f L (L^2) R := by unfold f; positivity
  rw [difference,evaluated hL hG _ _ _ _ _ hb,evaluated hL hG _ _ _ _ _ ha,torus hL,
    add_sub_add_right_eq_sub,matched,period,f,f,← sub_eq_add_neg (R^2) (p^2),
    Real.sqrt_div h.le,Real.sqrt_div (by positivity),Real.sqrt_mul h.le]
  have h₁ : 0 < √(R^2+L^2) := by positivity
  field_simp
  linear_combination -β * (√(R^2-p^2)) * (Real.sq_sqrt (show 0 ≤ R^2+L^2 by positivity))

def finitePart (L p t : ℝ) :=
  ((L^2-p^2)-p^2*L^2*t) / (√((1-p^2*t)*(1+L^2*t))+1)

theorem rationalize (hp : 0 < p) (hr : p < R) (L : ℝ) :
    √((R^2-p^2)*(R^2+L^2)) - R^2 = finitePart L p (R^2)⁻¹ := by
  have hR := hp.trans hr
  have h : 0 < R^2-p^2 := by nlinarith
  have e : (1-p^2*(R^2)⁻¹)*(1+L^2*(R^2)⁻¹) =
      ((R^2-p^2)*(R^2+L^2))/(R^2)^2 := by field_simp
  have h₁ : 0 ≤ (R^2-p^2)*(R^2+L^2) := by positivity
  rw [finitePart,e,sqrt_div h₁,sqrt_sq (sq_nonneg _),eq_div_iff (by positivity)]
  field_simp
  linear_combination Real.sq_sqrt h₁

theorem action_limit (hL : 0 < L) (hG : 0 < G) (hp : 0 < p)
    (β : ℝ) (ct : ℝ → ℝ → ℝ) :
    Tendsto (difference ct L G p β) atTop (𝓝 (β*(L^2-p^2)/(8*G*L^2))) := by
  have hc : ContinuousAt (finitePart L p) 0 := by
    unfold finitePart
    fun_prop (disch := positivity)
  have ht : Tendsto (fun R : ℝ => (R^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have H := (hc.tendsto.comp ht).const_mul (β/(4*G*L^2))
  rw [show β/(4*G*L^2) * finitePart L p 0 = β*(L^2-p^2)/(8*G*L^2) by
    simp [finitePart];ring] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop p] with R hr
  rw [cancel hL hG hp hr,rationalize hp hr]
  rfl

theorem free_energy (hL : 0 < L) (hG : 0 < G) (hT : 0 < T) (ct : ℝ → ℝ → ℝ) :
    Tendsto (fun R => T * difference ct L G (equilibrium L T) T⁻¹ R)
      atTop (𝓝 (free L G T (equilibrium L T) - thermalAdS G)) := by
  have h := (action_limit hL hG (p := equilibrium L T)
    (by unfold equilibrium; positivity) T⁻¹ ct).const_mul T
  convert h using 2
  unfold free equilibrium mass entropy thermalAdS
  field_simp
  ring

theorem latent_heat (hL : 0 < L) (hG : 0 < G) :
    critical L * entropy G (equilibrium L (critical L)) = 1 / (4*G) ∧
    mass L G (equilibrium L (critical L)) 0 - thermalAdS G = 1 / (4*G) := by
  rw [crossing_radius hL,critical,entropy,mass,thermalAdS]
  constructor <;> field_simp
  ring

end
end Theory.BTZAction
