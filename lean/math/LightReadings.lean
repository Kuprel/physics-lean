import math.VectorReadings
import math.FieldCalibration

/-!
# A driven test for the free light mode

Apply a unit current in the second spatial direction, varying only along
the first. Measure the transverse flux at finite, nonzero wave number.
The source in this test is never switched off. The conclusion concerns
a homogeneous static equilibrium and a freely propagating null wave.
-/
namespace Theory
noncomputable section
open Matrix Set Forces VectorReadings PhotonEnergy PhotonStability
  PhotonFromStability PhotonAction PhotonElimination MassiveResponse

namespace LightReadings

def momentum (q : ℝ) : Vec := ![0,q,0,0]
def current : Vec := ![0,0,1,0]
end LightReadings

open LightReadings

namespace LightReadings

variable {G : Type*} {s : G → Set ℝ} {gen : G} {vac M g b d u v q : ℝ}
  {J : Probe}

theorem square (q : ℝ) : ksq (momentum q) = q^2 := by
  norm_num [ksq_eq,momentum,vec4_2,vec4_3,pow_two]

theorem transverse (q : ℝ) : kdot (momentum q) current = 0 := by
  norm_num [kdot,momentum,current,Fin.sum_univ_four,vec4_2,vec4_3]

theorem component (q : ℝ) (A : Vec) :
    leading (momentum q) A 2 = q^2 * A 2 := by
  change candidate1 1 (-1) (momentum q) A 2 = _
  rw [candidate1,square]
  simp [momentum,vec4_2]

/-- The heavy field reduces the transverse stiffness. The factor remains
strictly positive even at the maximal mixing allowed by the energy floor. -/
def factor (M g q : ℝ) : ℝ := 1 - g^2 * q^2 / (M^2 + q^2)

theorem factor_bounds (hm : 0 < M) (hg : g^2 ≤ 1) (q : ℝ) :
    0 < factor M g q ∧ factor M g q ≤ 1 := by
  unfold factor
  have hM : 0 < M^2 := sq_pos_of_pos hm
  refine ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr ?_),sub_le_self _ (by positivity)⟩
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg q)]

def stiffness (M g u q : ℝ) : ℝ := factor M g q * q^2 + u

theorem band (hq : 0 < q) (below : q < M) : |ksq (momentum q)| < M^2 := by
  rw [square,abs_of_nonneg (sq_nonneg q)]
  exact pow_lt_pow_left₀ below hq.le (by decide)

/-- A transverse response stays above some fixed positive threshold
at arbitrarily small positive wave numbers. -/
def Threshold (signal : Vec → Vec → Vec) (M g b d u v : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ q : ℝ, 0 < q ∧ q < δ ∧ ∃ A B : Vec,
      extremum M g b d u v (momentum q) current A B ∧
      ε ≤ |signal (momentum q) A 2|

variable {L : ℝ} (lower : PremiseLinks.EnergyFloor (range (energy M g b d u v)) L)
  (heavy : 0 < M)

include lower heavy in
theorem positive (hq : 0 < q) : u < stiffness M g u q ∧ 0 < stiffness M g u q := by
  obtain ⟨_,_,_,hu,hg⟩ := restrictions lower
  have ht := mul_pos (factor_bounds heavy hg q).1 (sq_pos_of_pos hq)
  exact ⟨lt_add_of_pos_left _ ht,add_pos_of_pos_of_nonneg ht hu⟩

include lower heavy in
/-- Every positive wave number below the heavy mass has a driven
solution, including when the light mass is positive. -/
theorem driven (hq : 0 < q) (below : q < M) :
    ∃ A B, extremum M g b d u v (momentum q) current A B := by
  have hs := (positive lower heavy hq).2
  let a := (stiffness M g u q)⁻¹
  refine ⟨a • current,(solved lower heavy (band hq below) _ _).mpr ?_⟩
  have ht : leading (momentum q) current = q^2 • current := by
    funext i
    change candidate1 1 (-1) (momentum q) current i = _
    simp [candidate1,square,transverse]
  have lin : leading (momentum q) (a • current) = a • leading (momentum q) current :=
    map_smul (MassiveResponse.maxwell (momentum q)) a current
  rw [effective,square,lin,ht,smul_smul,smul_smul,smul_smul,← add_smul]
  change (factor M g q * a * q^2 + u * a) • current = current
  rw [show factor M g q * a * q^2 + u * a = stiffness M g u q * a by
    unfold stiffness
    ring, show stiffness M g u q * a = 1 from mul_inv_cancel₀ hs.ne',one_smul]

include lower heavy in
/-- Every equilibrium gives the same measured transverse flux, regardless
of the choice of potentials. -/
theorem transfer (hq : 0 < q) (below : q < M) {A B : Vec}
    (sol : extremum M g b d u v (momentum q) current A B) :
    leading (momentum q) A 2 = q^2 / stiffness M g u q := by
  have eq := congrFun ((solved lower heavy (band hq below) _ _).mp ⟨B,sol⟩) 2
  simp only [effective,square,Pi.add_apply,Pi.smul_apply,smul_eq_mul,component] at eq
  have h : stiffness M g u q * A 2 = 1 := by
    change factor M g q * (q^2 * A 2) + u * A 2 = 1 at eq
    unfold stiffness
    linear_combination eq
  rw [component,eq_div_iff (positive lower heavy hq).2.ne']
  linear_combination q^2 * h

include lower heavy

/-- A positive mass term gives an explicit screening bound at every
finite wavelength below the pole. -/
theorem screened (hu : 0 < u) (hq : 0 < q) (below : q < M) {A B : Vec}
    (sol : extremum M g b d u v (momentum q) current A B) :
    |leading (momentum q) A 2| ≤ q^2 / u := by
  have hs := positive lower heavy hq
  rw [transfer lower heavy hq below sol,abs_of_pos (div_pos (sq_pos_of_pos hq) hs.2)]
  exact div_le_div_of_nonneg_left (sq_nonneg q) hu hs.1.le

/-- In the massless branch the same detector reads at least one unit,
even with kinetic mixing. -/
theorem unscreened (hu : u = 0) (hq : 0 < q) (below : q < M) {A B : Vec}
    (sol : extremum M g b d u v (momentum q) current A B) :
    1 ≤ leading (momentum q) A 2 := by
  have hg := (restrictions lower).2.2.2.2
  rw [transfer lower heavy hq below sol,le_div_iff₀ (positive lower heavy hq).2,
    one_mul,stiffness,hu,add_zero]
  exact mul_le_of_le_one_left (sq_nonneg q) (factor_bounds heavy hg q).2

/-- This is an exact test on driven solutions. The forward implication
needs only one detected reading in each sufficiently small interval. -/
theorem threshold_iff : Threshold leading M g b d u v ↔ u = 0 := by
  constructor
  · rintro ⟨ε,he,detect⟩
    have hu := (restrictions lower).2.2.2.1
    by_contra h
    have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    have small : 0 < ε * u := mul_pos he hp
    obtain ⟨q,hq,hb,A,B,sol,read⟩ :=
      detect (min M (Real.sqrt (ε*u))) (lt_min heavy (Real.sqrt_pos.2 small))
    obtain ⟨below,hr⟩ := lt_min_iff.mp hb
    have hs : q^2 < ε * u := by
      simpa only [Real.sq_sqrt small.le] using
        (pow_lt_pow_left₀ hr hq.le (show 2 ≠ 0 by decide))
    exact (not_lt.mpr (read.trans (screened lower heavy hp hq below sol)))
      ((div_lt_iff₀ hp).mpr hs)
  · intro hu
    refine ⟨1,one_pos,?_⟩
    intro δ hd
    obtain ⟨q,hq,hb⟩ := exists_between (lt_min heavy hd)
    obtain ⟨below,lt⟩ := lt_min_iff.mp hb
    obtain ⟨A,B,sol⟩ := driven lower heavy hq below
    exact ⟨q,hq,lt,A,B,sol,(unscreened lower heavy hu hq below sol).trans (le_abs_self _)⟩

/-- The first conclusion is the source-free homogeneous static solution.
The second has null momentum and a genuinely nonzero field strength. -/
theorem free_light_mode (detect : Threshold leading M g b d u v) :
    (∃ A B : Vec, A ≠ 0 ∧ extremum M g b d u v 0 0 A B) ∧ lightMode M g b d u v := by
  have wave := massless_iff lower heavy
  have mode := wave.mpr ((threshold_iff lower heavy).mp detect)
  exact ⟨(FieldCalibration.static_iff_light_of_bound lower heavy).mp mode,mode⟩

/-- The measured Maxwell law, its action symmetry and the coefficients
of the original two-vector model, with the free mode now derived. -/
theorem flat (detect : Threshold leading M g b d u v) :
    PhysicalInputs.VectorEquation leading 1 (-1) 0 ∧
    PhysicalInputs.MasslessPhoton (Real.sqrt u) ∧ Gauge M g b d u ∧
    b = -1 ∧ d = -g ∧ v = 0 ∧ u = 0 ∧ g^2 ≤ 1 := by
  obtain ⟨hb,hd,hv,_,hg⟩ := restrictions lower
  have w := massless_iff lower heavy
  obtain ⟨_,mode⟩ := free_light_mode lower heavy detect
  obtain ⟨mass,gauge,_⟩ := photon lower heavy mode
  exact ⟨PhotonAction.equation,mass,gauge,hb,hd,hv,w.mp mode,hg⟩

/-- No other observable free light waves occur below the heavy pole.
Eliminating the massive field changes the coefficient of the vacuum
equation, but it never makes that coefficient zero in this band. -/
theorem vacuum_iff (detect : Threshold leading M g b d u v)
    {k : Vec} (hk : |ksq k| < M^2) (A : Vec) :
    (∃ B, extremum M g b d u v k 0 A B) ↔ leading k A = 0 := by
  obtain ⟨_,_,_,_,_,_,hu,hg⟩ := flat lower heavy detect
  have hm : 0 < M^2 := sq_pos_of_pos heavy
  have hd : 0 < M^2 + ksq k := by linarith [(abs_lt.mp hk).1]
  have pos : 0 < 1 - g^2 * ksq k / (M^2 + ksq k) := by
    apply sub_pos.mpr
    apply (div_lt_one hd).mpr
    rcases le_total 0 (ksq k) with h|h
    · linarith [mul_le_mul_of_nonneg_right hg h]
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h).trans_lt hd
  rw [solved lower heavy hk,hu,zero_smul,add_zero,effective,
    smul_eq_zero,or_iff_right pos.ne']

theorem null_of_threshold (detect : Threshold leading M g b d u v)
    {k A B : Vec} (hk : |ksq k| < M^2) (sol : extremum M g b d u v k 0 A B)
    (visible : ∃ i j, k i * A j - k j * A i ≠ 0) : ksq k = 0 := by
  have hz := (vacuum_iff lower heavy detect hk A).mp ⟨B,sol⟩
  exact light_travels_at_top_speed k A (fun i => congrFun hz i) visible

/-- For driven waves the measured Maxwell response is the leading term.
Keep the heavy correction and its quantitative error bound. -/
theorem driven_error (detect : Threshold leading M g b d u v)
    {k : Vec} {E : ℝ} (band : PhotonBounds.Band M E k) (I A : Vec)
    (sol : ∃ B, extremum M g b d u v k I A B) :
    HasSum (PhotonExpansion.term M g k A) (I - leading k A) ∧
    ‖I - leading k A‖ ≤ g^2 * E^2 / (M^2 - E^2) * ‖leading k A‖ := by
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := flat lower heavy detect
  obtain ⟨_,_,series,bound⟩ := from_floor lower band I A sol
  simpa only [hu,zero_smul,add_zero] using And.intro series bound

end LightReadings
end
end Theory
