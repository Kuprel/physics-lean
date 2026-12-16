import FromAxioms.QuantumConsequences

/-!
# A laboratory probability for an arbitrary complex response

Use the two-level subspace supplied by finite reconstruction. The
reference port has amplitude one. The signal port has amplitude z.
The preparation is normalized, so even a large response is measured
by an ordinary bounded probability. The fixed test is the same for
all preparations. A physical coupling to a source is a separate issue.
-/
namespace FromAxioms.TransitionMeter
open Matrix StateCount QubitFromModel QuantumTheory ModelOperations StateAutomorphisms
  QuantumConsequences KadisonWigner Universal
noncomputable section

def click (z : ℂ) := ‖z‖^2 / (1+‖z‖^2)

theorem same (z w : ℂ) : click z = click w ↔ ‖z‖^2 = ‖w‖^2 := by
  rw [click,click,div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem continuous : Continuous click := by
  unfold click
  exact (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
    (fun _ => by positivity)

def vector (z : ℂ) : Fin 2 → ℂ :=
  ((Real.sqrt (1+‖z‖^2) : ℂ)⁻¹) • ![z,1]

theorem normalized (z : ℂ) : star (vector z) ⬝ᵥ vector z = 1 := by
  have hp : (0:ℝ) < 1+‖z‖^2 := by positivity
  have h : (Real.sqrt (1+‖z‖^2) : ℂ)^2 = 1 + (‖z‖:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hp.le
  have hn : (Real.sqrt (1+‖z‖^2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  simp only [vector,dotProduct,Fin.sum_univ_two,Pi.star_apply,Pi.smul_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul,star_mul',Complex.star_def,
    map_inv₀,Complex.conj_ofReal,map_one,mul_one]
  field_simp
  linear_combination -h + Complex.conj_mul' z

theorem reading (z : ℂ) :
    ((basisP 0 * ketbra (vector z) (vector z) * basisP 0).trace).re = click z := by
  rw [trace_mul_cycle, basisP_eq, Matrix.single_mul_single_same,one_mul,
    trace_single_mul,one_smul]
  change (vector z 0 * star (vector z 0)).re = click z
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [vector,Pi.smul_apply,Matrix.cons_val_zero,smul_eq_mul,norm_mul,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+‖z‖^2),click,div_eq_inv_mul]

/-- The test and each preparation are original laboratory operations. -/
structure Meter {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W) where
  prepare : ℂ → W
  test : W →ₗ[ℝ] ℝ
  possible : ∀ z, prepare z ∈ O.states
  available : test ∈ O.effects
  born : ∀ z, test (prepare z) = click z

variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  {M : Model ρ S F H} {O : Family F}

theorem exists_meter (h : Rules M O) : Nonempty (Meter (O 2)) := by
  have hs : basisP (0 : Fin 2) * basisP 0 = basisP 0 := by
    rw [basisP_eq,Matrix.single_mul_single_same,one_mul]
  obtain ⟨C,hC,f,hf,he⟩ := projection_reading h (by decide : 1 ≤ 2)
    (basisP_hermitian 0) hs
  choose x hx eq using fun z => hC.states.surjOn (ketbra_mem (normalized z))
  exact ⟨⟨x,f,hx,hf,fun z => by rw [he _ (hx z),eq z,reading]⟩⟩

end
end FromAxioms.TransitionMeter
