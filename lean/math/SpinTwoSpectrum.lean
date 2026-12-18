import math.VariationalResponse
import math.GravitySign

/-!
# A conserved spin-two response from a lower energy bound

Start with all five coefficients undetermined. Count a real vacuum
plane wave as observable only when its linearized Riemann tensor is
nonzero. One of the two frequency signs must occur in the physical
momentum spectrum for every such wave. Closure allows wave packets
approaching a momentum without any normalizable eigenvector there.

If the conserved response is nonreciprocal, it admits a static vacuum
wave with nonzero tidal curvature. Either frequency sign then gives
arbitrarily negative energies by ordinary boosts. The argument uses
neither an action, a null dispersion relation nor a gauge condition.
The physical input connecting the equation to the spectrum is explicit
in `Covers`. It concerns only free solutions, never virtual exchange.
-/

namespace Theory.SpinTwoSpectrum
noncomputable section
open Matrix Forces VariationalResponse Reciprocity

abbrev Vec := Fin 4 → ℝ

def Conserves (a b c d e : ℝ) : Prop :=
  ∀ k h, Sym h → ∀ ν, divergence k (candidate a b c d e k h) ν = 0

def Observable (k : Vec) (h : Field) : Prop :=
  ∃ i j l m, riemann k h i j l m ≠ 0

def Mode (a b c d e : ℝ) (k : Vec) (h : Field) : Prop :=
  Sym h ∧ candidate a b c d e k h = 0 ∧ Observable k h

/-- Real waves have two frequency representatives. There is no prescribed
choice of sign or restriction to a mass shell. -/
def Covers (a b c d e : ℝ) (Ω : Set Vec) : Prop :=
  ∀ k h, Mode a b c d e k h → k ∈ closure Ω ∨ -k ∈ closure Ω

def Covariant (Ω : Set Vec) : Prop :=
  ∀ (Λ : Wigner.timeKeeping) (p : Vec), p ∈ Ω → Wigner.toMatrix Λ *ᵥ p ∈ Ω

def energies (Ω : Set Vec) : Set ℝ := (fun p => p 0) '' Ω

variable {a b c d e E : ℝ} {Ω : Set Vec}

/-- The static mode produces a tidal curvature visible to a pair of probes. -/
theorem tidal (a c : ℝ) : riemann tK (staticMode a c) 0 1 0 1 = (a-c)/2 := by
  simp [riemann, tK, staticMode]
  ring

theorem obstruction (hc : c ≠ a) :
    Mode a (-a) c (-c) a tK (staticMode a c) := by
  refine ⟨staticMode_symm a c, funext fun i => funext (staticMode_sourceless a c i),
    0, 1, 0, 1, ?_⟩
  rw [tidal]
  exact div_ne_zero (sub_ne_zero.mpr hc.symm) two_ne_zero

/-- The time component of the boosted static wave can be any real number. -/
theorem boost (r : ℝ) : ∃ Λ : Wigner.timeKeeping, (Wigner.toMatrix Λ *ᵥ tK) 0 = r := by
  let p : Vec := ![Real.sqrt (1 + r^2), r, 0, 0]
  have h0 : 0 < p 0 := Real.sqrt_pos.mpr (by positivity : 0 < 1 + r^2)
  have hi : Wigner.interval p = -(1 : ℝ)^2 := by
    simp [p, Wigner.interval, Real.sq_sqrt (by positivity : 0 ≤ 1 + r^2)]
  refine ⟨Wigner.mkFrame _ (Wigner.boost_isFrame one_pos hi h0)
    (Wigner.boost_time one_pos h0), ?_⟩
  rw [Wigner.toMatrix_mkFrame]
  simp [mulVec, dotProduct, Fin.sum_univ_four, tK, Wigner.boost, p]

/-- The free real modes themselves supply a definite spectrum. Take the
nonnegative frequency in the reference frame and include all its boosts.
No further particles or dispersion relation are put in by hand. -/
def orient (k : Vec) := if 0 ≤ k 0 then k else -k

def spectrum (a b c d e : ℝ) : Set Vec :=
  {p | ∃ k h, Mode a b c d e k h ∧
    ∃ Λ : Wigner.timeKeeping, Wigner.toMatrix Λ *ᵥ orient k = p}

theorem covers : Covers a b c d e (spectrum a b c d e) := by
  intro k h hm
  have hp : orient k ∈ closure (spectrum a b c d e) :=
    subset_closure ⟨k, h, hm, 1, by rw [Wigner.toMatrix_one, one_mulVec]⟩
  unfold orient at hp
  split at hp
  · exact Or.inl hp
  · exact Or.inr hp

theorem covariant : Covariant (spectrum a b c d e) := by
  rintro Λ _ ⟨k, h, hm, Λ', rfl⟩
  exact ⟨k, h, hm, Λ * Λ', by rw [Wigner.toMatrix_mul, mulVec_mulVec]⟩

theorem null (hc : Conserves a b c d e) (ha : a ≠ 0) (hr : Reciprocal a b c d e)
    {k : Vec} {h : Field} (hm : Mode a b c d e k h) : ksq k = 0 := by
  obtain ⟨rfl, rfl, rfl⟩ := (conserved_iff a b c d e).mp hc
  have hca := (reciprocal_iff _ _ _ _ _).mp hr
  subst c
  obtain ⟨_, he, i, j, l, m, hn⟩ := hm
  have hv : candidate 1 (-1) 1 (-1) 1 k h = 0 := by
    funext r s
    have hz := congrFun (congrFun he r) s
    rw [candidate_scale] at hz
    exact (mul_eq_zero.mp hz).resolve_left ha
  have ht := tr_einstein k h
  rw [hv, show tr 0 = 0 by simp [tr]] at ht
  have hq (r s : Fin 4) :
      ksq k * h r s = k r * contract k h s + k s * contract k h r - k r * k s * tr h := by
    have heq := congrFun (congrFun hv r) s
    simp only [candidate, Pi.zero_apply] at heq
    linear_combination heq + eta r s / 2 * ht
  have hz : ksq k * riemann k h i j l m = 0 := by
    rw [riemann]
    linear_combination (-1/2 : ℝ) * (k j * k l * hq i m + k i * k m * hq j l -
      k i * k l * hq j m - k j * k m * hq i l)
  exact (mul_eq_zero.mp hz).resolve_right hn
end
end Theory.SpinTwoSpectrum

namespace Theory.SpinTwoSpectrum
noncomputable section
open Matrix Forces VariationalResponse Reciprocity

variable {a b c d e E : ℝ} {Ω : Set Vec}

theorem floor_in_frame (hs : Covariant Ω) (hf : PremiseLinks.EnergyFloor (energies Ω) E)
    (Λ : Wigner.timeKeeping) {p : Vec} (hp : p ∈ closure Ω) :
    E ≤ (Wigner.toMatrix Λ *ᵥ p) 0 := by
  have hclosed : IsClosed {q : Vec | E ≤ (Wigner.toMatrix Λ *ᵥ q) 0} := by
    apply isClosed_le continuous_const
    simp only [mulVec, dotProduct]
    fun_prop
  exact closure_minimal (fun q hq => hf _ ⟨_, hs Λ q hq, rfl⟩) hclosed hp

theorem exclude_static (hs : Covariant Ω) (hf : PremiseLinks.EnergyFloor (energies Ω) E) :
    ¬ (tK ∈ closure Ω ∨ -tK ∈ closure Ω) := by
  rintro (hp | hp)
  · obtain ⟨Λ,hΛ⟩ := boost (E-1)
    linarith [floor_in_frame hs hf Λ hp]
  · obtain ⟨Λ,hΛ⟩ := boost (1-E)
    have hb := floor_in_frame hs hf Λ hp
    rw [mulVec_neg, Pi.neg_apply, hΛ] at hb
    linarith

theorem reciprocal (hc : Conserves a b c d e) (hm : Covers a b c d e Ω)
    (hs : Covariant Ω) (hf : PremiseLinks.EnergyFloor (energies Ω) E) :
    Reciprocal a b c d e := by
  obtain ⟨rfl, rfl, rfl⟩ := (conserved_iff a b c d e).mp hc
  rw [reciprocal_iff]
  exact by_contra fun hn => exclude_static hs hf (hm _ _ (obstruction hn))

/-- The action needed by weak-field uniqueness is a conclusion. -/
theorem action (hc : Conserves a b c d e) (hm : Covers a b c d e Ω)
    (hs : Covariant Ω) (hf : PremiseLinks.EnergyFloor (energies Ω) E) :
    Generates (quadratic a b c d e) a b c d e :=
  generates_quadratic (reciprocal hc hm hs hf)

theorem uniqueness (hc : Conserves a b c d e) (hm : Covers a b c d e Ω)
    (hs : Covariant Ω) (hf : PremiseLinks.EnergyFloor (energies Ω) E)
    (k : Vec) (h : Field) (hh : Sym h) (i j : Fin 4) :
    candidate a b c d e k h i j = 2 * a * einstein k h i j :=
  only_einstein_of_reciprocal hc (reciprocal hc hm hs hf) k h hh i j

/-- Even the zero operator is excluded. It allows all static curvatures. -/
theorem nonzero (hc : Conserves a b c d e) (hm : Covers a b c d e Ω)
    (hs : Covariant Ω) (hf : PremiseLinks.EnergyFloor (energies Ω) E) : a ≠ 0 := by
  have hr := (reciprocal_iff _ _ _ _ _).mp (reciprocal hc hm hs hf)
  obtain ⟨rfl, rfl, rfl⟩ := (conserved_iff a b c d e).mp hc
  subst c
  rintro rfl
  apply exclude_static hs hf
  apply hm tK (staticMode 1 0)
  refine ⟨staticMode_symm 1 0, ?_, (obstruction (zero_ne_one : (0 : ℝ) ≠ 1)).2.2⟩
  funext i j
  simp [candidate]

/-- The lower bound is imposed on just the observable free modes. -/
def Stable (a b c d e : ℝ) : Prop :=
  ∃ E, PremiseLinks.EnergyFloor (energies (spectrum a b c d e)) E

theorem action_of_stable (hc : Conserves a b c d e) (hs : Stable a b c d e) :
    Generates (quadratic a b c d e) a b c d e := by
  obtain ⟨_, hf⟩ := hs
  exact action hc covers covariant hf

/-- Conversely every nonzero conserved reciprocal candidate has a lower
bound on this entire spectrum, including all boosted frames. -/
theorem bounded (hc : Conserves a b c d e) (ha : a ≠ 0) (hr : Reciprocal a b c d e) :
    PremiseLinks.EnergyFloor (energies (spectrum a b c d e)) 0 := by
  rintro _ ⟨_, ⟨k, h, hm, Λ, rfl⟩, rfl⟩
  have hi : Wigner.interval k = 0 := by
    simpa only [ksq_eq, Wigner.interval, sq] using null hc ha hr hm
  have ht : k 0 ≠ 0 := by
    intro he
    unfold Wigner.interval at hi
    have hz : k = 0 := by
      apply funext
      refine forall_fin4 he ?_ ?_ ?_ <;> simp only [Pi.zero_apply] <;>
        nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    obtain ⟨i, j, l, m, hn⟩ := hm.2.2
    exact hn (by simp [riemann, hz])
  apply le_of_lt
  apply (Wigner.isFrame_toMatrix Λ).forward (Wigner.toMatrix_time Λ)
  · unfold orient
    split
    · exact hi.le
    · simpa [Wigner.interval] using hi.le
  · unfold orient
    split
    · exact lt_of_le_of_ne (by assumption) ht.symm
    · exact neg_pos.mpr (lt_of_not_ge (by assumption))

theorem stable_iff (hc : Conserves a b c d e) :
    Stable a b c d e ↔ a ≠ 0 ∧ Reciprocal a b c d e := by
  constructor
  · rintro ⟨_,hf⟩
    exact ⟨nonzero hc covers covariant hf, reciprocal hc covers covariant hf⟩
  · rintro ⟨ha,hr⟩
    exact ⟨0, bounded hc ha hr⟩

theorem stable_iff_action (hc : Conserves a b c d e) :
    Stable a b c d e ↔ a ≠ 0 ∧ ∃ S, Generates S a b c d e := by
  rw [stable_iff hc, action_iff]
end
end Theory.SpinTwoSpectrum
