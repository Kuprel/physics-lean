import math.ConicalDegeneracy

/-!
# Predicting the two intensive quantities from exact-level growth

Take the high-energy limit of the logarithm of the degeneracy on the
excitation lattice. Differentiate this limiting function with respect
to mass and charge independently. No interchange of derivative and
limit is required. The results predict the thermal period and the
electric potential difference of the spherical solution.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle.Exact (rate high_energy rounded)

def levels (E : ℝ) (s : ℕ) := ⌊(s:ℝ)^2*E⌋₊
def statistical (n : ℕ) (E F : ℝ) := limUnder atTop (rate n (levels E) (levels F))
def equationOfState (n : ℕ) (L M Q : ℝ) := statistical n ((L*M+Q)/2) ((L*M-Q)/2)
def period (n : ℕ) (L M Q : ℝ) := deriv (fun x => equationOfState n L x Q) M
def bias (n : ℕ) (L M Q : ℝ) :=
  -(deriv (equationOfState n L M) Q) / period n L M Q

variable {n : ℕ} {L E F x v w : ℝ}

theorem statistical_eq (hn : 0 < n) (hE : 0 < E) (hF : 0 < F) :
    statistical n E F = ThermalCircle.growth n E F :=
  (high_energy hn (rounded hE) (rounded hF) hE hF).limUnder_eq

theorem root_response (hn : 0 < n) {f : ℝ → ℝ}
    (d : HasDerivAt f v x) (p : 0 < f x) :
    HasDerivAt (fun y => 2*π*√((n:ℝ)*f y/12)) (π*v/chiral n (f x)) x := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : 0 < chiral n (f x) := by unfold chiral; positivity
  refine (((((d.const_mul (n:ℝ)).div_const 12).sqrt (by positivity))).const_mul (2*π)).congr_deriv ?_
  rw [radical hn p]
  field_simp

theorem response (hn : 0 < n) {f g : ℝ → ℝ}
    (a : HasDerivAt f v x) (b : HasDerivAt g w x) (p : 0 < f x) (q : 0 < g x) :
    HasDerivAt (fun y => statistical n (f y) (g y))
      (π*v/chiral n (f x)+π*w/chiral n (g x)) x := by
  apply ((root_response hn a p).fun_add (root_response hn b q)).congr_of_eventuallyEq
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds p),
    b.continuousAt.eventually (lt_mem_nhds q)] with y hy hz
  rw [statistical_eq hn hy hz,ThermalCircle.growth,mul_add]

theorem responses (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    let M := (E+F)/L
    let Q := E-F
    period n L M Q = π*(L/2)/chiral n E + π*(L/2)/chiral n F ∧
    deriv (equationOfState n L M) Q = π*(1/2)/chiral n E + π*(-1/2)/chiral n F := by
  intro M Q
  have e : (L*M+Q)/2 = E := by unfold M Q; field_simp; ring
  have f : (L*M-Q)/2 = F := by unfold M Q; field_simp; ring
  have a := (hasDerivAt_id' M).const_mul L
  rw [mul_one] at a
  have b := hasDerivAt_id' Q
  have dm := response hn ((a.add_const Q).div_const 2) ((a.sub_const Q).div_const 2)
    (by simpa only [e] using hE) (by simpa only [f] using hF)
  have dq := response hn ((b.const_add (L*M)).div_const 2) ((b.const_sub (L*M)).div_const 2)
    (by simpa only [e] using hE) (by simpa only [f] using hF)
  rw [e,f] at dm dq
  exact ⟨dm.deriv,dq.deriv⟩

theorem predict (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    let M := (E+F)/L
    let Q := E-F
    let p := outer n L E F
    let q := innerRoot n L E F
    Regular L p q (period n L M Q)⁻¹ ∧ bias n L M Q = voltage L p q := by
  intro M Q p q
  have a : 0 < chiral n E := by unfold chiral; positivity
  have b : 0 < chiral n F := by unfold chiral; positivity
  have z := separated hn hL hE hF
  have r := responses hn hL hE hF
  rw [regular_iff z hL,voltage_eq ((abs_nonneg _).trans_lt z),bias,r.1,r.2]
  unfold q temperature outer innerRoot
  constructor <;> field_simp <;> ring

end
end Theory.ThermalSphere
