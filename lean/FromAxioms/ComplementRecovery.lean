import FromAxioms.Stinespring
import FromAxioms.Landauer
import FromAxioms.Entanglement

/-!
# Erasure and reconstruction on the surviving region

Recovery is a single trace-preserving channel working on every logical
matrix. Reconstruction intertwines logical operators and their adjoints on
the code, including off-diagonal matrix units.
-/
namespace FromAxioms.ComplementRecovery
open Matrix QuantumChannels QuantumCode Composite Shannon Universal
open scoped Kronecker ComplexOrder
noncomputable section
variable {K A B J : Type*} [Fintype K] [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq K] [DecidableEq A] [DecidableEq B]

def Recovers (V : Matrix (A × B) K ℂ) : Prop :=
  ∃ R : Decoder B K, IsChannel R ∧ ∀ ρ, R (ptraceA (V * ρ * Vᴴ)) = ρ

def Reconstructs (V : Matrix (A × B) K ℂ) : Prop :=
  ∀ X : Matrix K K ℂ, ∃ Y : Matrix B B ℂ,
    ∀ i, Y * block V i = block V i * X ∧ Yᴴ * block V i = block V i * Xᴴ

variable [Nonempty K]

omit [DecidableEq A] in
theorem erasure {V : Matrix (A × B) K ℂ} (hv : Vᴴ * V = 1) :
    Recovers V ↔ Correctable (block V) := by
  constructor
  · rintro ⟨R,hR,h⟩
    obtain ⟨L,hl,eq⟩ := hR.kraus
    have he : R = operation L := LinearMap.ext eq
    rw [he] at h
    let W := fun p : A × (B × K) => L p.2 * block V p.1
    have iden : ∀ ρ, evolve W ρ = (1 : ℂ) • ρ := by
      intro ρ
      rw [one_smul]
      refine Eq.trans ?_ (h ρ)
      rw [Stinespring.reduce]
      change _ = operation L (∑ i, block V i * ρ * (block V i)ᴴ)
      simp only [map_sum,composition,evolve,Fintype.sum_prod_type,W]
    refine ⟨R,hR,fun i => ?_⟩
    rw [he, restores_iff]
    exact fun j => scalar_kraus W iden (i,j)
  · rintro ⟨R,hR,h⟩
    exact ⟨R,hR,fun ρ => by rw [Stinespring.reduce]; exact recovery hR h (complete hv) ρ⟩

omit [Nonempty K] in
private theorem lift_op (L : J → Matrix K B ℂ) (hl : ∑ j, (L j)ᴴ * L j = 1)
    (X : Matrix K K ℂ) (M : Matrix B K ℂ)
    (h : ∀ j, ∃ z : ℂ, L j * M = z • (1 : Matrix K K ℂ)) :
    (∑ j, (L j)ᴴ * X * L j) * M = M * X := by
  calc
    _ = ∑ j, ((L j)ᴴ * L j) * M * X := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨z,e⟩ := h j
      simp only [Matrix.mul_assoc, e, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.sum_mul, ← Matrix.sum_mul, hl, Matrix.one_mul]

omit [DecidableEq A] in
theorem criterion {V : Matrix (A × B) K ℂ} (hv : Vᴴ * V = 1) :
    Recovers V ↔ Reconstructs V := by
  rw [erasure hv]
  constructor
  · rintro ⟨R,hR,h⟩ X
    obtain ⟨L,hl,eq⟩ := hR.kraus
    have he : R = operation L := LinearMap.ext eq
    rw [he] at h
    refine ⟨∑ j, (L j)ᴴ * X * L j,fun i => ?_⟩
    have e := (restores_iff _ _).mp (h i)
    refine ⟨lift_op L hl X _ e, ?_⟩
    simpa only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc] using lift_op L hl Xᴴ _ e
  · intro h
    apply (exact_iff _).mpr
    intro i j
    let M := (block V i)ᴴ * block V j
    have comm (X : Matrix K K ℂ) : M * X = X * M := by
      obtain ⟨Y,hy⟩ := h X
      have e := congrArg Matrix.conjTranspose (hy i).2
      simp only [conjTranspose_mul,conjTranspose_conjTranspose] at e
      unfold M
      rw [Matrix.mul_assoc, ← (hy j).1, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
    obtain ⟨q⟩ := ‹Nonempty K›
    refine ⟨M q q, ?_⟩
    change M = _
    ext a b
    have e := congrArg (fun N : Matrix K K ℂ => N q b) (comm (single q a 1))
    by_cases hab : a = b <;>
      simpa [Matrix.mul_apply, single_apply, one_apply, hab, Ne.symm, eq_comm] using e

section Boundary
open Locc

/-- Attach a singlet and give one qubit to each side of the cut. -/
def edge (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((A × Fin 2) × (B × Fin 2)) ((A × Fin 2) × (B × Fin 2)) ℂ :=
  (ρ ⊗ₖ singlet).submatrix (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
    (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)))

def spin (x : Fin 2 × Fin 2) := (Real.sqrt (1/2) : ℂ) * singletVec x

def encode (ψ : A × B → ℂ) (x : (A × Fin 2) × (B × Fin 2)) :=
  ψ (x.1.1,x.2.1) * spin (x.1.2,x.2.2)

theorem spin_state : ketbra spin spin = singlet := by
  ext i j
  have sq : (Real.sqrt (1/2) : ℂ)^2 = ((1/2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  simp only [ketbra_apply,spin,star_mul,Complex.star_def,Complex.conj_ofReal,
    singlet,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.star_apply]
  rw [← sq]
  ring

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem pure (ψ φ : A × B → ℂ) :
    ketbra (encode ψ) (encode φ) = edge (ketbra ψ φ) := by
  ext i j
  unfold edge
  rw [← spin_state]
  simp only [ketbra_apply,encode,submatrix_apply,kronecker_apply,star_mul]
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem marginals (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceB (edge ρ) = ptraceB ρ ⊗ₖ ptraceB singlet ∧
    ptraceA (edge ρ) = ptraceA ρ ⊗ₖ ptraceA singlet := by
  constructor <;> ext i j <;>
    simp [ptraceA_apply,ptraceB_apply,edge,Fintype.sum_prod_type,
      Finset.sum_mul,mul_add,Finset.sum_add_distrib]

omit [DecidableEq A] [DecidableEq B] in
theorem isometric (ψ φ : A × B → ℂ) :
    star (encode ψ) ⬝ᵥ encode φ = star ψ ⬝ᵥ φ := by
  rw [← ketbra_trace, pure, ← ptraceB_trace, (marginals _).1, trace_kronecker,
    ptraceB_trace, ptraceB_trace, singlet_trace, mul_one, ketbra_trace]

theorem boundary {ρ : Matrix (A × B) (A × B) ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ptraceB (ptraceB (edge ρ)) = ptraceB ρ ∧
    ptraceB (ptraceA (edge ρ)) = ptraceA ρ ∧
    vonNeumann 1 (ptraceB (edge ρ)) = vonNeumann 1 (ptraceB ρ) + Real.log 2 ∧
    vonNeumann 1 (ptraceA (edge ρ)) = vonNeumann 1 (ptraceA ρ) + Real.log 2 := by
  rw [(marginals _).1, (marginals _).2, ptraceB_kronecker, ptraceB_kronecker,
    ptraceB_trace, ptraceA_trace, singlet_trace, one_smul, one_smul,
    Landauer.product_entropy one_pos (ptraceB_posSemidef hp) ((ptraceB_trace ρ).trans ht)
      (ptraceB_posSemidef singlet_posSemidef) ((ptraceB_trace singlet).trans singlet_trace),
    Landauer.product_entropy one_pos (ptraceA_posSemidef hp) ((ptraceA_trace ρ).trans ht)
      (ptraceA_posSemidef singlet_posSemidef) ((ptraceA_trace singlet).trans singlet_trace),
    (singlet_reduced_entropy 1).1, (singlet_reduced_entropy 1).2, one_mul]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Boundary
end
end FromAxioms.ComplementRecovery
