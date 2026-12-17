import FromAxioms.TorusReadings
import FromAxioms.PhysicalInputs
import FromAxioms.QEDGauge
import FromAxioms.StaticResponse
import FromAxioms.QEDCoulomb

/-!
# Charged species and static exchange from the A19 family scan

Charges in the scan are in units of one weak transition. The two
members of a weak pair cannot both have charge magnitude below 1/2.
In a minimal family one can choose a colour triplet with this bound
and matching readings for both hands. No anomaly or polarization
test is needed for that choice. The pickup tests further identify
the colourless charged lepton.

The exchange results use the static Dirac current and the Maxwell
energy of the project. The charge unit remains an arbitrary positive
scale, and no particle mass or value of the fine-structure constant
is inferred from the scan.
-/

namespace FromAxioms.ChargeReadings
noncomputable section
open Charges ChiralCharges SourceNode FamilyReadings
open PhysicalInputs (Charged)
open QEDScattering Matrix

variable {l : List Kind}

/-- A charge and its colour label occur on both sides of the scan. -/
def paired (l : List Kind) (c i : ℕ) (q : ℝ) : Prop :=
  (⟨c,i,q⟩ : Reading) ∈ scan (leftKinds l) ∧
  (⟨c,i,q⟩ : Reading) ∈ scan (rightKinds l)

theorem half_bound (q : ℝ) : 1 / 2 ≤ |q| ∨ 1 / 2 ≤ |down q| := by
  by_cases h : 1 / 2 ≤ |q|
  · exact Or.inl h
  · right
    apply le_trans _ (neg_le_abs (down q))
    unfold down
    linarith [le_abs_self q]

theorem charged_of_bound {q : ℝ} (h : 1 / 2 ≤ |q|) : Charged q :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) h)

/-- One observed transition already suffices, even without a census,
minimality, a weight bound or a handedness test. -/
theorem transition {k : Kind} (hk : k ∈ l) (hc : 0 < k.colours)
    (hp : 1 < k.partners) :
    ∃ r ∈ scan l, Charged r.charge ∧ 1 / 2 ≤ |r.charge| := by
  have mem (i : ℕ) (hi : i < k.partners) :
      (⟨k.colours,0,Q k i⟩ : Reading) ∈ scan l :=
    List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨0,List.mem_range.mpr hc,rfl⟩⟩⟩
  have step : down (Q k 0) = Q k 1 := by
    simp [down, Q, third]
    ring
  rcases half_bound (Q k 0) with h | h
  · exact ⟨_, mem 0 (by omega), charged_of_bound h, h⟩
  · rw [step] at h
    exact ⟨_, mem 1 hp, charged_of_bound h, h⟩

/-- Every right singlet in the measured list has a matching left
reading for each colour. The unmatched state is on the left. -/
theorem singlet_pair (h : Measurements l) {c i : ℕ} {q : ℝ}
    (hk : singlet c q ∈ l) (hi : i < c) : paired l c i q := by
  have hm : singlet c q ∈ rightKinds l :=
    List.mem_filter.mpr ⟨hk, by simp [singlet]⟩
  have hr : (⟨c,i,q⟩ : Reading) ∈ scan (rightKinds l) := by
    refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
    rw [singlet_modes (by rfl : (singlet c q).partners = 1)]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  obtain ⟨_,_,b,_,_,_,p⟩ := populations h
  exact ⟨p.mem_iff.mpr (List.mem_cons_of_mem (upper b) hr), hr⟩

/-- The witness belongs to the original sample, for every ordering.
Every colour of this species is present with both handednesses. -/
theorem charged_species (h : A19.familyTest l) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged q ∧ 1 / 2 ≤ |q| := by
  obtain ⟨q,e,p⟩ := fermion_family h
  rcases half_bound q with hu | hd
  · have mem : singlet 3 q ∈ l := p.mem_iff.mpr (by simp [family, singlet])
    exact ⟨q, fun _ hi => singlet_pair h.toMeasurements mem hi, charged_of_bound hu, hu⟩
  · have mem : singlet 3 (down q) ∈ l := p.mem_iff.mpr (by simp [family, singlet])
    exact ⟨down q, fun _ hi => singlet_pair h.toMeasurements mem hi, charged_of_bound hd, hd⟩

/-- No larger uniform bound follows from the family scan alone. In
this family every reading, of either hand, has magnitude exactly 1/2. -/
theorem sharp :
    ∃ s, A19.familyTest s ∧ ∀ r ∈ scan s, |r.charge| = 1 / 2 := by
  refine ⟨family (1/2) (-1/2), family_test _ _, ?_⟩
  norm_num [scan, family, modes, orbit, Q, third, down, neutrino, List.range_succ]

/-- The same species works for every positive choice of the charge
unit. The unit is not determined by the relative charge measurements. -/
theorem scaled_species (h : A19.familyTest l) (e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged (e*q) ∧ e/2 ≤ |e*q| := by
  obtain ⟨q,occurs,hq,bound⟩ := charged_species h
  refine ⟨q, occurs, mul_ne_zero he.ne' hq, ?_⟩
  rw [abs_mul, abs_of_pos he, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left bound he.le

/-- The current comes from a rest spinor satisfying the free Dirac
equation. Its time component recovers the chosen physical charge. -/
theorem rest_source (a m : ℝ) :
    dirac m ![m,0,0,0] *ᵥ restIn = 0 ∧
    chargeCurrent a restIn = ![a,0,0,0] :=
  ⟨(rest_external m).1, (restCurrent_eq_chargeCurrent a).symm.trans (rest_current a)⟩

theorem positive_exchange {a : ℝ} (ha : Charged a)
    (ξ : ℝ) (k : Four) (h0 : k 0 = 0)
    (hk : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0) :
    0 < exchange ξ k (chargeCurrent a restIn) (chargeCurrent a restIn) ∧
    exchange ξ k (chargeCurrent a restIn) (chargeCurrent a restIn) =
      a ^ 2 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  rw [(rest_source a 0).2, sq a]
  exact ⟨PhysicalInputs.like_charge_exchange ξ a ha k h0 hk, static_exchange ξ a a k h0⟩

/-- A single charge in the scan gives positive exchange at every
nonzero spatial momentum, in every gauge. No charge is supplied. -/
theorem like_charge_exchange (h : A19.familyTest l) (e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged (e*q) ∧
      ∀ (ξ : ℝ) (k : Four), k 0 = 0 → k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0 →
        0 < exchange ξ k (chargeCurrent (e*q) restIn) (chargeCurrent (e*q) restIn) ∧
        exchange ξ k (chargeCurrent (e*q) restIn) (chargeCurrent (e*q) restIn) =
          (e*q) ^ 2 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  obtain ⟨q,occurs,hq,_⟩ := scaled_species h e he
  exact ⟨q, occurs, hq, positive_exchange hq⟩

/-- The sign is that of the Maxwell energy after subtracting the two
self energies. Every solution has this value. The photon potential
provides such a solution for every gauge parameter. -/
theorem maxwell_energy (h : A19.familyTest l) (e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged (e*q) ∧
      (∀ ξ, StaticResponse.Solves (fun a k => photon ξ k (restCurrent a))) ∧
      ∀ A, StaticResponse.Solves A → ∀ k : Four, k 0 = 0 → Forces.ksq k ≠ 0 →
        0 < StaticResponse.between A (e*q) (e*q) k ∧
        StaticResponse.between A (e*q) (e*q) k =
          (e*q) ^ 2 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  obtain ⟨q,occurs,hq,test⟩ := like_charge_exchange h e he
  refine ⟨q, occurs, hq, StaticResponse.existence, ?_⟩
  intro A ha k h0 hk
  have ne : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0 := by
    rw [Forces.ksq_eq, h0] at hk
    simpa [sq] using hk
  rw [StaticResponse.one_photon_of_maxwell ha 1 _ _ k h0 hk, ← (rest_source (e*q) 0).2]
  exact test 1 k h0 ne

section Coupled
open QEDGauge

/-- The measured charge can also be used as the coupling of the
polynomial Maxwell–Dirac example. This is an existence result in
the massless model, distinct from the static rest calculation. -/
theorem maxwell_dirac (h : A19.familyTest l) (e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged (e*q) ∧
      MaxwellDirac polyD polyConst polyConj (e*q) 0 (examplePotential (e*q)) exampleSpinor ∧
      current polyConst polyConj exampleSpinor ≠ 0 ∧
      Maxwell.fieldStrength polyD (examplePotential (e*q)) ≠ 0 ∧
      (∑ μ, polyD μ (current polyConst polyConj exampleSpinor μ)) = 0 ∧
      ∀ χ u, PhaseLaw polyD (polyConst (Complex.I * (e*q : ℝ))) χ u →
        polyConj u * u = 1 →
        MaxwellDirac polyD polyConst polyConj (e*q) 0
          (examplePotential (e*q) + Maxwell.grad polyD χ) (u • exampleSpinor) := by
  obtain ⟨q,occurs,hq,_⟩ := scaled_species h e he
  have solve := example_maxwell_dirac (e*q)
  obtain ⟨_,cur,field⟩ := example_nonzero _ hq
  exact ⟨q, occurs, hq, solve, cur, field, example_current_conserved (e*q),
    fun χ u hu hc => maxwell_dirac_gauge polyD polyConst polyConj polyD_commuting
      (e*q) 0 _ _ χ u hu hc solve⟩

end Coupled

section Position
open QEDCoulomb MeasureTheory FourierTransform
open scoped SchwartzMap RealInnerProductSpace

/-- For the same species that raises the static field energy, the
continuum one-photon kernel has the Coulomb transform in every
gauge. Its negative gradient is strictly outward away from zero. -/
theorem coulomb (h : A19.familyTest l) (e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged (e*q) ∧
      (∀ A, StaticResponse.Solves A → ∀ k : Four, k 0 = 0 → Forces.ksq k ≠ 0 →
        0 < StaticResponse.between A (e*q) (e*q) k) ∧
      ∀ ε : ℝ, 0 < ε →
        (∀ (ξ : ℝ) (φ : 𝓢(Space, ℂ)),
          (∫ k, staticKernel ξ (e*q) (e*q) ε k • (𝓕 φ) k) =
            ∫ x, potential (e*q) (e*q) ε x • φ x) ∧
        ∀ x : Space, x ≠ 0 →
          -gradient (potential (e*q) (e*q) ε) x =
            ((e*q) ^ 2 / (4 * Real.pi * ε * ‖x‖ ^ 2)) • (‖x‖⁻¹ • x) ∧
          0 < ⟪-gradient (potential (e*q) (e*q) ε) x, x⟫ := by
  obtain ⟨q,occurs,hq,_,energy⟩ := maxwell_energy h e he
  refine ⟨q, occurs, hq, fun A ha k h0 hk => (energy A ha k h0 hk).1,
    fun ε hε => ⟨fun ξ φ => coulomb_from_exchange ξ _ _ _ φ, ?_⟩⟩
  intro x hx
  rw [sq (e*q)]
  exact ⟨coulomb_force _ _ _ _ hx, (force_sign _ _ _ hε x hx).1.mpr (mul_self_pos.mpr hq)⟩

end Position

/-- A paired colourless reading is the unique right colourless
singlet, even before either pickup is used. -/
theorem colourless_pair (h : A19.familyTest l) {u y : ℝ} (p : l.Perm (family u y))
    (q : ℝ) : paired l 1 0 q ↔ q = y := by
  constructor
  · intro hp
    obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hp.2
    obtain ⟨_,hand,one⟩ := right_shape h.toMeasurements hk
    rw [singlet_modes one] at hm
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hm
    obtain ⟨c,_,e⟩ := Reading.mk.inj eq
    have sk : singlet 1 q = k := by
      cases k
      simp only at hand one c e
      simp [singlet, hand, one, c, e]
    have mem : singlet 1 q ∈ family u y :=
      p.mem_iff.mp (sk.symm ▸ (List.mem_filter.mp hk).1)
    simpa [family, singlet] using mem
  · rintro rfl
    exact singlet_pair h.toMeasurements
      (p.mem_iff.mpr (by simp [family, singlet])) (by decide)

/-- The scan need not give a charged colourless pair. -/
theorem scan_alone :
    ∃ s, A19.familyTest s ∧ ∀ q, paired s 1 0 q → ¬ Charged q := by
  have h := family_test 0 0
  refine ⟨_, h, fun q hq => ?_⟩
  exact fun ne => ne ((colourless_pair h (List.Perm.refl _) q).mp hq)

open PolarizationRates ChargeTests
variable {A B : ArrayProbe} {m : ℕ}

/-- The two pickup settings identify the charged lepton in the same
list, with its signed charge fixed in weak-transition units. -/
theorem electron_charge (h : A19.familyTest l) (hm : 0 < m)
    (test : A19.polarization A B (copies m l)) (q : ℝ) :
    paired l 1 0 q ↔ q = -1 :=
  colourless_pair h (TorusReadings.measured_charges h hm test) q

theorem electron_exchange (h : A19.familyTest l) (hm : 0 < m)
    (test : A19.polarization A B (copies m l)) (e : ℝ) (he : 0 < e) :
    paired l 1 0 (-1) ∧ Charged (-e) ∧
      ∀ (ξ : ℝ) (k : Four), k 0 = 0 → k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ≠ 0 →
        0 < exchange ξ k (chargeCurrent (-e) restIn) (chargeCurrent (-e) restIn) ∧
        exchange ξ k (chargeCurrent (-e) restIn) (chargeCurrent (-e) restIn) =
          e ^ 2 / (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
  have ne : Charged (-e) := neg_ne_zero.mpr he.ne'
  refine ⟨(electron_charge h hm test _).mpr rfl, ne, ?_⟩
  intro ξ k h0 hk
  simpa only [neg_sq] using positive_exchange ne ξ k h0 hk

end
end FromAxioms.ChargeReadings
