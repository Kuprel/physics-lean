import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing a proposed evaporation channel at the endpoint

The kernel is Φ ψ χ x y = ⟪x, Φ(|ψ⟩⟨χ|) y⟫. Its rank and trace can be
tested without guessing a scattering operator. Shifting only one side
of the kernel tests the absolute energy convention. Shifting both sides
would cancel a common time-dependent phase.

No gravitational field equation or existence of the channel is asserted.
-/

namespace FromAxioms.EvaporationEndpoint
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type} (b : HilbertBasis ι ℂ K)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (W : ℝ → K ≃ₗᵢ[ℂ] K)
    (remnant : H → ℝ) (Φ : H → H → K → K → ℂ)

/-- Fixing the bra and its test vector leaves a linear operator on kets.
These are ordinary channel properties. No norm or rank is imposed. -/
structure Channel : Prop where
  columns : ∀ χ y, ∃ A : H →ₗ[ℂ] K, ∀ ψ x, Φ ψ χ x y = ⟪x, A ψ⟫_ℂ
  adjoint : ∀ ψ χ x y, Φ χ ψ y x = conj (Φ ψ χ x y)
  positive : ∀ ψ x, 0 ≤ (Φ ψ ψ x x).re

def CompleteTrace : Prop :=
  ∀ ψ χ, HasSum (fun i => Φ ψ χ (b i) (b i)) ⟪χ, ψ⟫_ℂ

/-- Vanishing minors indexed by pairs (input, output test). -/
def Minors : Prop :=
  ∀ ψ χ x y a z, Φ ψ χ x y * Φ a a z z = Φ ψ a x z * Φ a χ z y

def Energy : Prop :=
  ∀ t ψ χ x y, Φ (U t ψ) χ (W t x) y = Φ ψ χ x y

def Scatters : Prop :=
  (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧
  ∃ V : H →ₗᵢ[ℂ] K, (∀ t ψ, V (U t ψ) = W t (V ψ)) ∧
    ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ

theorem necessary (h : Scatters U W remnant Φ) :
    CompleteTrace b Φ ∧ Minors Φ ∧ Energy U W Φ := by
  obtain ⟨_, V, hv, hΦ⟩ := h
  refine ⟨fun ψ χ => ?_, fun ψ χ x y a z => ?_, fun t ψ χ x y => ?_⟩
  · simp_rw [hΦ, mul_comm (⟪_, V ψ⟫_ℂ)]
    simpa using b.hasSum_inner_mul_inner (V χ) (V ψ)
  · simp only [hΦ]
    ring
  · rw [hΦ, hΦ, hv, LinearIsometryEquiv.inner_map_map]

private theorem pivot [Nontrivial H] (hc : Channel Φ) (ht : CompleteTrace b Φ) :
    ∃ a z c, 0 < c ∧ Φ a a z z = (c : ℝ) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : H)
  have hex : ∃ i, Φ a a (b i) (b i) ≠ 0 := by
    by_contra! he
    have h := (ht a a).tsum_eq.symm
    simp [he, ha] at h
  obtain ⟨i, hi⟩ := hex
  let c := (Φ a a (b i) (b i)).re
  have eq : Φ a a (b i) (b i) = (c : ℂ) := by
    have hh := congrArg Complex.im (hc.adjoint a a (b i) (b i))
    rw [Complex.conj_im] at hh
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have hne : c ≠ 0 := by intro hz; simp [eq, hz] at hi
  exact ⟨a, b i, c, lt_of_le_of_ne (hc.positive a _) (Ne.symm hne), eq⟩

/-- Construct a single amplitude from a nonzero column by dividing it by
the square root of its diagonal entry. No dimension bound is used. -/
theorem factor [Nontrivial H] (hc : Channel Φ) (ht : CompleteTrace b Φ)
    (hm : Minors Φ) :
    ∃ V : H →ₗᵢ[ℂ] K, ∀ ψ χ x y, Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ := by
  obtain ⟨a,z,c,hc0,he⟩ := pivot b Φ hc ht
  obtain ⟨A,hA⟩ := hc.columns a z
  let V := (Real.sqrt c : ℂ)⁻¹ • A
  have hf (ψ χ : H) (x y : K) : Φ ψ χ x y = ⟪x, V ψ⟫_ℂ * ⟪V χ, y⟫_ℂ := by
    have h := hm ψ χ x y a z
    rw [he, hc.adjoint χ a y z, hA, hA, inner_conj_symm] at h
    have hs : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hc0.le]
    simp only [V, LinearMap.smul_apply, inner_smul_right, inner_smul_left, map_inv₀,
      Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← sq, inv_pow, hs, ← h, mul_comm (Φ _ _ _ _),
      inv_mul_cancel_left₀ (by exact_mod_cast hc0.ne')]
  have iso (χ ψ : H) : ⟪V χ, V ψ⟫_ℂ = ⟪χ, ψ⟫_ℂ := by
    rw [← b.tsum_inner_mul_inner, ← (ht ψ χ).tsum_eq]
    exact tsum_congr fun i => by rw [hf, mul_comm]
  exact ⟨V.isometryOfInner iso, hf⟩

/-- Trace preservation alone cannot exclude a remnant. Its absence is a
separate physical condition even when the radiation map is isometric. -/
theorem criterion [Nontrivial H] (hc : Channel Φ) :
    Scatters U W remnant Φ ↔ (∀ ψ, ‖ψ‖ = 1 → remnant ψ = 0) ∧
      CompleteTrace b Φ ∧ Minors Φ ∧ Energy U W Φ := by
  refine ⟨fun h => ⟨h.1, necessary b U W remnant Φ h⟩, ?_⟩
  rintro ⟨hr, ht, hm, he⟩
  obtain ⟨V,hV⟩ := factor b Φ hc ht hm
  refine ⟨hr, V, fun t ψ => ?_, hV⟩
  obtain ⟨a,ha⟩ := exists_ne (0 : H)
  have hn : ⟪V a, V a⟫_ℂ ≠ 0 := by simp [ha]
  apply ext_inner_left ℂ
  intro v
  obtain ⟨x, rfl⟩ := (W t).surjective v
  have h := he t ψ a x (V a)
  rw [hV, hV] at h
  rw [LinearIsometryEquiv.inner_map_map]
  exact mul_right_cancel₀ hn h

end
end FromAxioms.EvaporationEndpoint
