import FromAxioms.VectorReadings
import FromAxioms.FieldCalibration

/-!
# A driven test for the free light mode

Apply a unit current in the second spatial direction, varying only along
the first. Measure the transverse flux at finite, nonzero wave number.
The source in this test is never switched off. The conclusion concerns
a homogeneous static equilibrium and a freely propagating null wave.
-/
namespace FromAxioms
noncomputable section
open Matrix Set Forces SourceNode VectorReadings PhotonEnergy PhotonStability
  PhotonFromStability PhotonAction PhotonElimination MassiveResponse

namespace LightReadings

def momentum (q : ℝ) : Vec := ![0,q,0,0]
def current : Vec := ![0,0,1,0]

end LightReadings

open LightReadings

/-- A fixed detector threshold can be met at arbitrarily long wavelengths.
Neither the potentials nor the heavy response are prescribed. -/
def SourceNode.A19.currentTest (J : Probe) (M g b d u v : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ q : ℝ, 0 < q ∧ q < δ ∧ ∃ A B : Vec,
      extremum M g b d u v (momentum q) current A B ∧
      ε ≤ |response J (momentum q) A 2|

namespace LightReadings

variable {G : Type*} {s : G → Set ℝ} {gen : G} {vac M g b d u v q : ℝ}
  {J : Probe} (flux : A19.flux J) (floor : A22 s)
  (trials : A22.vectorTrials s gen vac M g b d u v)

theorem square (q : ℝ) : ksq (momentum q) = q^2 := by
  norm_num [ksq_eq,momentum,vec4_2,vec4_3,pow_two]

theorem transverse (q : ℝ) : kdot (momentum q) current = 0 := by
  norm_num [kdot,momentum,current,Fin.sum_univ_four,vec4_2,vec4_3]

theorem component (q : ℝ) (A : Vec) :
    leading (momentum q) A 2 = q^2 * A 2 := by
  change candidate1 1 (-1) (momentum q) A 2 = _
  rw [candidate1,square]
  simp [momentum,vec4_2]

include flux in
theorem reading (k A : Vec) : response J k A = leading k A := by
  rw [VectorReadings.maxwell flux]
  rfl

include floor trials in
theorem trial_floor : ∃ L, PremiseLinks.EnergyFloor (range (energy M g b d u v)) L := by
  obtain ⟨l,h⟩ := floor gen
  refine ⟨l - vac,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨e,he,le⟩ := attainable trials x
  linarith [show l ≤ e from h he]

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

include floor trials in
theorem positive (hq : 0 < q) : u < stiffness M g u q ∧ 0 < stiffness M g u q := by
  obtain ⟨L,hL⟩ := trial_floor floor trials
  obtain ⟨_,_,_,hu,hg⟩ := restrictions hL
  have ht := mul_pos (factor_bounds trials.heavy hg q).1 (sq_pos_of_pos hq)
  exact ⟨lt_add_of_pos_left _ ht,add_pos_of_pos_of_nonneg ht hu⟩

theorem band (hq : 0 < q) (below : q < M) : |ksq (momentum q)| < M^2 := by
  rw [square,abs_of_nonneg (sq_nonneg q)]
  exact pow_lt_pow_left₀ below hq.le (by decide)

include floor trials in
/-- Every positive wave number below the heavy mass has a driven
solution, including when the light mass is positive. -/
theorem driven (hq : 0 < q) (below : q < M) :
    ∃ A B, extremum M g b d u v (momentum q) current A B := by
  obtain ⟨L,hL⟩ := trial_floor floor trials
  have hs := (positive floor trials hq).2
  let a := (stiffness M g u q)⁻¹
  refine ⟨a • current,(solved hL trials.heavy (band hq below) _ _).mpr ?_⟩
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

include flux floor trials in
/-- Every equilibrium gives the same measured transverse flux, regardless
of the choice of potentials. -/
theorem transfer (hq : 0 < q) (below : q < M) {A B : Vec}
    (sol : extremum M g b d u v (momentum q) current A B) :
    response J (momentum q) A 2 = q^2 / stiffness M g u q := by
  obtain ⟨L,hL⟩ := trial_floor floor trials
  have eq := congrFun ((solved hL trials.heavy (band hq below) _ _).mp ⟨B,sol⟩) 2
  simp only [effective,square,Pi.add_apply,Pi.smul_apply,smul_eq_mul,component] at eq
  have h : stiffness M g u q * A 2 = 1 := by
    change factor M g q * (q^2 * A 2) + u * A 2 = 1 at eq
    unfold stiffness
    linear_combination eq
  rw [reading flux,component,eq_div_iff (positive floor trials hq).2.ne']
  linear_combination q^2 * h

include flux floor trials

/-- A positive mass term gives an explicit screening bound at every
finite wavelength below the pole. -/
theorem screened (hu : 0 < u) (hq : 0 < q) (below : q < M) {A B : Vec}
    (sol : extremum M g b d u v (momentum q) current A B) :
    |response J (momentum q) A 2| ≤ q^2 / u := by
  have hs := positive floor trials hq
  rw [transfer flux floor trials hq below sol,abs_of_pos (div_pos (sq_pos_of_pos hq) hs.2)]
  exact div_le_div_of_nonneg_left (sq_nonneg q) hu hs.1.le

/-- In the massless branch the same detector reads at least one unit,
even with kinetic mixing. -/
theorem unscreened (hu : u = 0) (hq : 0 < q) (below : q < M) {A B : Vec}
    (sol : extremum M g b d u v (momentum q) current A B) :
    1 ≤ response J (momentum q) A 2 := by
  obtain ⟨_,hL⟩ := trial_floor floor trials
  have hg := (restrictions hL).2.2.2.2
  rw [transfer flux floor trials hq below sol,le_div_iff₀ (positive floor trials hq).2,
    one_mul,stiffness,hu,add_zero]
  exact mul_le_of_le_one_left (sq_nonneg q) (factor_bounds trials.heavy hg q).2

/-- This is an exact test on driven solutions. The forward implication
needs only one detected reading in each sufficiently small interval. -/
theorem test_iff : A19.currentTest J M g b d u v ↔ u = 0 := by
  constructor
  · rintro ⟨ε,he,detect⟩
    obtain ⟨_,hL⟩ := trial_floor floor trials
    have hu := (restrictions hL).2.2.2.1
    by_contra h
    have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    have small : 0 < ε * u := mul_pos he hp
    obtain ⟨q,hq,hb,A,B,sol,read⟩ :=
      detect (min M (Real.sqrt (ε*u))) (lt_min trials.heavy (Real.sqrt_pos.2 small))
    obtain ⟨below,hr⟩ := lt_min_iff.mp hb
    have hs : q^2 < ε * u := by
      simpa only [Real.sq_sqrt small.le] using
        (pow_lt_pow_left₀ hr hq.le (show 2 ≠ 0 by decide))
    exact (not_lt.mpr (read.trans (screened flux floor trials hp hq below sol)))
      ((div_lt_iff₀ hp).mpr hs)
  · intro hu
    refine ⟨1,one_pos,?_⟩
    intro δ hd
    obtain ⟨q,hq,hb⟩ := exists_between (lt_min trials.heavy hd)
    obtain ⟨below,lt⟩ := lt_min_iff.mp hb
    obtain ⟨A,B,sol⟩ := driven floor trials hq below
    exact ⟨q,hq,lt,A,B,sol,(unscreened flux floor trials hu hq below sol).trans (le_abs_self _)⟩

/-- The first conclusion is the source-free homogeneous static solution.
The second has null momentum and a genuinely nonzero field strength. -/
theorem free_light_mode (detect : A19.currentTest J M g b d u v) :
    (∃ A B : Vec, A ≠ 0 ∧ extremum M g b d u v 0 0 A B) ∧ lightMode M g b d u v := by
  obtain ⟨_,_,trial,_,_,_,_,_,wave⟩ := two_derivative_electromagnetism flux floor trials
  have mode := wave.mpr ((test_iff flux floor trials).mp detect)
  exact ⟨(FieldCalibration.static_iff_light floor gen vac trial trials.heavy).mp mode,mode⟩

/-- The measured Maxwell law, its action symmetry and the coefficients
of the original two-vector model, with the free mode now derived. -/
theorem flat (detect : A19.currentTest J M g b d u v) :
    PhysicalInputs.VectorEquation (response J) 1 (-1) 0 ∧
    PhysicalInputs.MasslessPhoton (Real.sqrt u) ∧ Gauge M g b d u ∧
    b = -1 ∧ d = -g ∧ v = 0 ∧ u = 0 ∧ g^2 ≤ 1 := by
  obtain ⟨eq,_,_,hb,hd,hv,_,hg,w⟩ := two_derivative_electromagnetism flux floor trials
  obtain ⟨_,mode⟩ := free_light_mode flux floor trials detect
  obtain ⟨_,hL⟩ := trial_floor floor trials
  obtain ⟨mass,gauge,_⟩ := photon hL trials.heavy mode
  exact ⟨eq,mass,gauge,hb,hd,hv,w.mp mode,hg⟩

/-- No other observable free light waves occur below the heavy pole.
Eliminating the massive field changes the coefficient of the vacuum
equation, but it never makes that coefficient zero in this band. -/
theorem vacuum_iff (detect : A19.currentTest J M g b d u v)
    {k : Vec} (hk : |ksq k| < M^2) (A : Vec) :
    (∃ B, extremum M g b d u v k 0 A B) ↔ response J k A = 0 := by
  obtain ⟨_,hL⟩ := trial_floor floor trials
  obtain ⟨_,_,_,_,_,_,hu,hg⟩ := flat flux floor trials detect
  have hm : 0 < M^2 := sq_pos_of_pos trials.heavy
  have hd : 0 < M^2 + ksq k := by linarith [(abs_lt.mp hk).1]
  have pos : 0 < 1 - g^2 * ksq k / (M^2 + ksq k) := by
    apply sub_pos.mpr
    apply (div_lt_one hd).mpr
    rcases le_total 0 (ksq k) with h|h
    · linarith [mul_le_mul_of_nonneg_right hg h]
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h).trans_lt hd
  rw [solved hL trials.heavy hk,hu,zero_smul,add_zero,effective,reading flux,
    smul_eq_zero,or_iff_right pos.ne']

theorem null_wave (detect : A19.currentTest J M g b d u v)
    {k A B : Vec} (hk : |ksq k| < M^2) (sol : extremum M g b d u v k 0 A B)
    (visible : ∃ i j, k i * A j - k j * A i ≠ 0) : ksq k = 0 := by
  have hz := (vacuum_iff flux floor trials detect hk A).mp ⟨B,sol⟩
  rw [VectorReadings.maxwell flux] at hz
  exact light_travels_at_top_speed k A (fun i => congrFun hz i) visible

/-- For driven waves the measured Maxwell response is the leading term.
Keep the heavy correction and its quantitative error bound. -/
theorem driven_error (detect : A19.currentTest J M g b d u v)
    {k : Vec} {E : ℝ} (band : PhotonBounds.Band M E k) (I A : Vec)
    (sol : ∃ B, extremum M g b d u v k I A B) :
    HasSum (PhotonExpansion.term M g k A) (I - response J k A) ∧
    ‖I - response J k A‖ ≤ g^2 * E^2 / (M^2 - E^2) * ‖response J k A‖ := by
  obtain ⟨_,hL⟩ := trial_floor floor trials
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := flat flux floor trials detect
  obtain ⟨_,_,series,bound⟩ := from_floor hL band I A sol
  rw [reading flux]
  simpa only [hu,zero_smul,add_zero] using And.intro series bound

omit flux floor trials in
/-- A single calibrated detector and a single closed spectrum work for
every stable mixing and nonnegative mass term. The new experiment
separates the two branches without selecting a mixing coefficient. -/
theorem examples :
    ∃ P : Probe, A19.flux P ∧ A22 (fun _ : Unit => Ici (0:ℝ)) ∧
      ∀ M g u : ℝ, 0 < M → g^2 ≤ 1 → 0 ≤ u →
        A22.vectorTrials (fun _ : Unit => Ici (0:ℝ)) () 0 M g (-1) (-g) u 0 ∧
        (A19.currentTest P M g (-1) (-g) u 0 ↔ u = 0) ∧
        (lightMode M g (-1) (-g) u 0 ↔ u = 0) := by
  obtain ⟨⟨P,hP⟩,lower,_⟩ := example_trials 0 le_rfl
  refine ⟨P,hP,lower,?_⟩
  intro M g u hm hg hu
  have hL := suffices_for_floor M hu hg
  have test : A22.vectorTrials (fun _ : Unit => Ici (0:ℝ)) () 0 M g (-1) (-g) u 0 := by
    refine ⟨hm,isClosed_Ici,?_⟩
    intro x ε he
    refine ⟨0,mem_Ici.mpr le_rfl,?_⟩
    exact add_nonneg (add_nonneg le_rfl (hL _ ⟨x,rfl⟩)) he.le
  exact ⟨test,test_iff hP lower test,massless_iff hL hm⟩

end LightReadings
end
end FromAxioms
