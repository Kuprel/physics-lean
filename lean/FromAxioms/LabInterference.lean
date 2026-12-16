import FromAxioms.TransitionMeter
import FromAxioms.PremiseLinks

/-!
# Recovering a remote matrix element from one binary experiment

Split a control bit into two paths, apply V in the second path, insert
a phase and recombine. The Gram matrix of the two output components
gives a density matrix on the control bit. Use the reconstructed yes/no
test at phases 1 and i. causal locality applies to those two real probabilities.
Both coherent control of V and preparation of the input field states
are physical hypotheses.
-/
namespace FromAxioms.LabInterference
open Matrix StateAutomorphisms ModelOperations QuantumTheory QuantumConsequences
  QubitFromModel KadisonWigner PremiseLinks
open scoped ComplexOrder
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

structure Port (O : Operations W) where
  C : W →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ
  chart : Identifies O C
  yes : W →ₗ[ℝ] ℝ
  available : yes ∈ O.effects
  read : ∀ x ∈ O.states, yes x = (C x 0 0).re

theorem exists_port {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
    {S : Set V} {M : Model ρ S F H} {ops : Family F} (r : Rules M ops) :
    Nonempty (Port (ops 2)) := by
  have hs : basisP (0 : Fin 2) * basisP 0 = basisP 0 := by
    rw [basisP_eq,Matrix.single_mul_single_same,one_mul]
  obtain ⟨C,hC,f,hf,he⟩ := projection_reading r (by decide : 1 ≤ 2)
    (basisP_hermitian 0) hs
  refine ⟨⟨C,hC,f,hf,fun x hx => ?_⟩⟩
  rw [he _ hx,trace_mul_cycle,hs,basisP_eq,trace_single_mul,one_smul]

variable {O : Operations W} (D : Port O)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def output (x y : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  (4 * ‖x‖^2 : ℝ)⁻¹ • gram ℂ ![x+y,x-y]

theorem density {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = ‖x‖) :
    output x y ∈ densities (Fin 2) := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨(posSemidef_gram ℂ _).smul (by positivity : 0 ≤ (4 * ‖x‖^2 : ℝ)⁻¹),?_⟩
  have he : ‖x+y‖^2 + ‖x-y‖^2 = 4*‖x‖^2 := by
    rw [parallelogram_law_with_norm ℂ,hy]
    ring
  have ht : (gram ℂ ![x+y,x-y]).trace = ((4*‖x‖^2 : ℝ) : ℂ) := by
    rw [← he]
    simp only [trace,Fin.sum_univ_two,diag_apply,gram_apply,cons_val_zero,cons_val_one,
      inner_self_eq_norm_sq_to_K,Complex.ofReal_add,Complex.ofReal_pow]
    rfl
  rw [output,trace_smul,ht,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀]
  exact_mod_cast (by positivity : 0 < 4 * ‖x‖^2).ne'

theorem realization {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = ‖x‖) :
    ∃ a ∈ O.states, D.C a = output x y :=
  D.chart.states.surjOn (density hx hy)

theorem frequency {x y : E} {a : W} (ha : a ∈ O.states) (h : D.C a = output x y) :
    D.yes a = (4 * ‖x‖^2)⁻¹ * ‖x+y‖^2 := by
  rw [D.read a ha,h]
  simp only [output,Matrix.smul_apply,gram_apply,cons_val_zero,inner_self_eq_norm_sq_to_K,
    Complex.real_smul,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re]

/-- No disturbance of the yes frequencies at the remote port. -/
def independent (U V : E ≃ₗ[ℂ] E) :=
  ∀ x : E, x ≠ 0 → ∀ c : ℂ, c = 1 ∨ c = Complex.I →
    ∀ a ∈ O.states, ∀ b ∈ O.states,
      D.C a = output x (c • V x) →
      D.C b = output (U x) (c • V (U x)) → D.yes b = D.yes a

def preserves (U : E ≃ₗ[ℂ] E) := ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y

theorem lengths {U : E ≃ₗ[ℂ] E} (h : preserves U) (x : E) : ‖U x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),h,norm_eq_sqrt_re_inner (𝕜 := ℂ) x]

theorem coherence {U V : E ≃ₗ[ℂ] E} (hu : preserves U) (hv : preserves V)
    (h : independent D U V) (x : E) (hx : x ≠ 0)
    {c : ℂ} (hc : c = 1 ∨ c = Complex.I) :
    (c * inner ℂ (U x) (V (U x))).re = (c * inner ℂ x (V x)).re := by
  have hc' : ‖c‖ = 1 := by rcases hc with rfl|rfl <;> simp
  have eq (v : E) : ‖c • V v‖ = ‖v‖ := by rw [norm_smul,hc',one_mul,lengths hv]
  obtain ⟨a,ha,ea⟩ := realization D hx (eq x)
  obtain ⟨b,hb,eb⟩ := realization D ((map_ne_zero_iff U U.injective).mpr hx) (eq (U x))
  have hz := h x hx c hc a ha b hb ea eb
  rw [frequency D hb eb,frequency D ha ea,lengths hu] at hz
  have hp := norm_pos_iff.mpr hx
  have e := mul_left_cancel₀ (by positivity : (4 * ‖x‖^2)⁻¹ ≠ 0) hz
  simp only [norm_add_sq (𝕜 := ℂ),inner_smul_right,eq,lengths hu,RCLike.re_to_complex] at e
  linarith

theorem no_signal {U V : E ≃ₗ[ℂ] E} (hu : preserves U) (hv : preserves V)
    (h : independent D U V) : NoSignal U V.toLinearMap := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  change inner ℂ (U x) (V (U x)) = inner ℂ x (V x)
  apply Complex.ext
  · simpa using coherence D hu hv h x hx (Or.inl rfl)
  · simpa only [Complex.I_mul_re,neg_inj] using coherence D hu hv h x hx (Or.inr rfl)

end
end FromAxioms.LabInterference
