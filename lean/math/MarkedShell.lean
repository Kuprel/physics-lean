import math.TraceSpectrum
import math.TraceTime

/-!
# An orthonormal basis at fixed energy with prescribed vacuum and singles

The vacuum and each normalized single-particle trace occupy the
corresponding elementary labels. For degenerate levels the choice
of the other orthonormal basis vectors remains free.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open EnergyMultiplicities Module
open QuantumField (phase)
open scoped InnerProductSpace

variable {n p : ℕ}

def oneMode (i : Mode n) : Counts n := Finsupp.single i 1

theorem elementary (i : Mode n) : charge (oneMode i) = size i := by
  rw [oneMode,charge,Finsupp.weight_single,one_smul]

def marked (n p : ℕ) : Set (Shell n p) :=
  {a | a.val = 0 ∨ ∃ i, a.val = oneMode i}

theorem weight_marked {a : Shell n p} (h : a ∈ marked n p) :
    p = 0 ∨ 1 < p ∧ p ≤ n := by
  have e := a.property
  rcases h with z|⟨i,hi⟩
  · left
    rw [z,charge,map_zero] at e
    exact e.symm
  · right
    rw [hi,elementary,size] at e
    omega

instance marked_unique (n p : ℕ) : Subsingleton (marked n p) := by
  constructor
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  have e := a.property.trans b.property.symm
  apply Subtype.ext
  apply Subtype.ext
  change a.val = b.val
  rcases ha with za|⟨i,hi⟩ <;> rcases hb with zb|⟨j,hj⟩
  · exact za.trans zb.symm
  · rw [za,hj,elementary,size,charge,map_zero] at e
    omega
  · rw [hi,zb,elementary,size,charge,map_zero] at e
    omega
  · rw [hi,hj,elementary,elementary,size,size] at e
    rw [hi,hj,show i = j from Fin.ext (by omega)]

variable [NeZero n]

def special (n p : ℕ) [NeZero n] : level (matrixFlow n) p := by
  by_cases z : 1 < p
  · exact ⟨(‖Slater.single n p‖:ℂ)⁻¹ • Slater.single n p, (level _ _).smul_mem _
      (show Slater.single n p ∈ level (matrixFlow n) p from Slater.single_time z)⟩
  by_cases h : p = 0
  · exact ⟨empty n,fun t => by rw [fixed_empty,h]; simp [phase]⟩
  exact 0

theorem special_zero (n : ℕ) [NeZero n] : (special n 0).val = empty n := by simp [special]

theorem special_positive (h : 1 < p) :
    (special n p).val = (‖Slater.single n p‖:ℂ)⁻¹ • Slater.single n p := by
  simp [special,h]

theorem marked_unit {a : Shell n p} (ha : a ∈ marked n p) : ‖special n p‖ = 1 := by
  change ‖(special n p).val‖ = 1
  rcases weight_marked ha with rfl|⟨h,hp⟩
  · rw [special_zero,norm_empty]
  have nz : Slater.single n p ≠ 0 := mt (Slater.exclusion h).mp (not_lt.mpr hp)
  rw [special_positive h,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]

noncomputable instance shell_type (n p : ℕ) : Fintype (Shell n p) := Fintype.ofFinite _

theorem block_exists (n p : ℕ) [NeZero n] :
    ∃ b : OrthonormalBasis (Shell n p) ℂ (level (matrixFlow n) p),
      ∀ i ∈ marked n p, b i = special n p := by
  refine Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := fun _ => special n p) (s := marked n p) ?_ ?_
  · rw [matrix_count,count,Nat.card_eq_fintype_card]
  · exact orthonormal_subsingleton_iff.mpr fun i => marked_unit i.property

def block (n p : ℕ) [NeZero n] := (block_exists n p).choose

theorem block_marked (a : Shell n p) (h : a ∈ marked n p) : block n p a = special n p :=
  (block_exists n p).choose_spec a h

end
end Theory.MatrixOscillator.TraceBasis
