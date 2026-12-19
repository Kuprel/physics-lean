import math.MatrixIdle
import math.RegisterExchange

/-!
# Restricting controls on one pair of qubits

Keep the quantum states and tests at every capacity. The bit controls
in `lab` fix the plus projector. At capacity four the controls fix a
chosen set of products. Larger registers in this example retain all
unitaries. The final construction restricts the last bit of a chosen
register to test the role of width.
-/

namespace Theory.RegisterControls
noncomputable section
open Matrix QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample PairWigner PairGates StateAutomorphisms KadisonWigner
open ModelOperations ManyTables ManyBitPauli LocalExperiments TableLocality UnitaryActions
open scoped ComplexOrder Kronecker TensorProduct

def plus : Space 2 := ⟨Qubit.ρ 1 0 0, hermitian_mem_span (Qubit.ρ_isHermitian ..)⟩
def ground : Space 2 := ⟨basisP 0, hermitian_mem_span PairGroup.pole_mem.1.isHermitian⟩

theorem plus_mem : plus.val ∈ densities (Fin 2) :=
  ⟨(Qubit.ρ_posSemidef_iff ..).mpr (by norm_num),Qubit.ρ_trace ..⟩

theorem ground_mem : ground.val ∈ densities (Fin 2) := PairGroup.pole_mem

def joint (x y : Space 2) : Space 4 := kronEquiv 2 2 (x ⊗ₜ[ℝ] y)

variable {ι : Type}

def fixing {n : ℕ} (S : Set ι) (x : ι → Space n) : Operations (Space n) where
  states := (family n).states
  effects := (family n).effects
  valid := (family n).valid
  changes := {
    carrier := {g | g ∈ (family n).changes ∧ ∀ i ∈ S, g (x i) = x i}
    one_mem' := ⟨(family n).changes.one_mem,fun _ _ => rfl⟩
    mul_mem' := by
      rintro g h ⟨hg,eg⟩ ⟨hh,eh⟩
      exact ⟨(family n).changes.mul_mem hg hh,fun i hi =>
        (congrArg g (eh i hi)).trans (eg i hi)⟩ }
  onto := fun g hg => (family n).onto g hg.1

def bit := fixing Set.univ (fun _ : Unit => plus)

theorem bit_fixed {g} (hg : g ∈ bit.changes) : g plus = plus := hg.2 () trivial

def lab (S : Set ι) (x y : ι → Space 2) : QuantumTheory.Family quantumSystem
  | 2 => bit
  | 4 => fixing S (fun i => joint (x i) (y i))
  | n => family n

theorem large (S : Set ι) (x y : ι → Space 2) {n : ℕ} (hn : 4 < n) : lab S x y n = family n := by
  unfold lab
  split <;> first | rfl | omega

theorem unchanged (S : Set ι) (x y : ι → Space 2) (n : ℕ) :
    (lab S x y n).states = (family n).states ∧
    (lab S x y n).effects = (family n).effects ∧
    (lab S x y n).changes ≤ (family n).changes := by
  unfold lab
  split
  · exact ⟨rfl,rfl,fun _ h => h.1⟩
  · exact ⟨rfl,rfl,fun _ h => h.1⟩
  · exact ⟨rfl,rfl,le_rfl⟩

theorem flip_mem : turn Qubit.σx ∈ bit.changes := by
  refine ⟨⟨Qubit.σx,?_,rfl⟩,fun _ _ => Subtype.ext ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σx,Matrix.one_apply]
  · change Qubit.σx * Qubit.ρ 1 0 0 * Qubit.σxᴴ = Qubit.ρ 1 0 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σx,Qubit.ρ_eq]

theorem flip_moves : turn Qubit.σx ground ≠ ground := by
  intro e
  have h := congrArg (fun z : Space 2 => z.val 0 0) e
  change (Qubit.σx * basisP (0 : Fin 2) * Qubit.σxᴴ) 0 0 = basisP (0 : Fin 2) 0 0 at h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply] at h
  norm_num [Qubit.σx,basisP_eq,Matrix.single_apply] at h

private theorem nonzero_entry {z : Space 2} (hz : z.val ∈ densities (Fin 2)) :
    ∃ i j, z.val i j ≠ 0 := by
  by_contra! h
  have e : z.val = 0 := Matrix.ext h
  have t := hz.2
  simp [e] at t

theorem joint_left_inj {z : Space 2} (hz : z.val ∈ densities (Fin 2)) :
    Function.Injective (fun x => joint x z) := by
  obtain ⟨k,l,hkl⟩ := nonzero_entry hz
  intro x y h
  have e := congrArg QuantumReadings.unpack h
  simp only [joint,QuantumReadings.unpack_product] at e
  apply Subtype.ext
  ext i j
  have a := congrArg (fun A : Mat => A (i,k) (j,l)) e
  exact mul_right_cancel₀ hkl a

theorem joint_right_inj {z : Space 2} (hz : z.val ∈ densities (Fin 2)) :
    Function.Injective (joint z) := by
  obtain ⟨k,l,hkl⟩ := nonzero_entry hz
  intro x y h
  have e := congrArg QuantumReadings.unpack h
  simp only [joint,QuantumReadings.unpack_product] at e
  apply Subtype.ext
  ext i j
  have a := congrArg (fun A : Mat => A (k,i) (l,j)) e
  exact mul_left_cancel₀ hkl a

theorem on_joint {f : Module.End ℝ (Space 4)} {g h : Module.End ℝ (Space 2)}
    (act : ∀ z, (lastTable model.tables 0).table (f z) =
      TensorProduct.map g h ((lastTable model.tables 0).table z)) (x y : Space 2) :
    f (joint x y) = joint (g x) (h y) := by
  let K := kronEquiv 2 2
  apply K.symm.injective
  change K.symm (f (joint x y)) = K.symm (K _)
  have e : K.symm (f (joint x y)) =
      TensorProduct.map g h (K.symm (K (x ⊗ₜ[ℝ] y))) := act _
  rw [e,K.symm_apply_apply,K.symm_apply_apply,TensorProduct.map_tmul]

def label (x y : Space 2) := point standard (x.val ⊗ₖ y.val)

/-- A single set of requested changes for *all* the laboratories.
It contains controlled Z, which fixes both 0+ and +0 but moves ++. -/
def requests : PairFromModel.Changes where
  carrier := {R | R ∈ pairChanges ∧ R (label ground plus) = label ground plus ∧
    R (label plus ground) = label plus ground}
  one_mem' := ⟨pairChanges.one_mem,rfl,rfl⟩
  mul_mem' := by
    rintro R S ⟨hr,a,b⟩ ⟨hs,c,d⟩
    exact ⟨pairChanges.mul_mem hr hs,(congrArg R c).trans a,(congrArg R d).trans b⟩
  inv_mem' := by
    rintro R ⟨hr,a,b⟩
    exact ⟨pairChanges.inv_mem hr,(R.symm_apply_eq.mpr a.symm),
      (R.symm_apply_eq.mpr b.symm)⟩

def phase (i : Index) : ℂ := if i = (1,1) then -1 else 1

def cz : Mat := Matrix.diagonal phase

theorem cz_unitary : czᴴ * cz = 1 := by
  ext i j
  simp [cz,Matrix.mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply,phase]
  split_ifs <;> simp_all

theorem cz_entry (A : Mat) (i j : Index) :
    conjN cz A i j = phase i * A i j * star (phase j) := by
  simp [conjN_apply,cz,Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem cz_ground (A : BitMat) :
    conjN cz (ground.val ⊗ₖ A) = ground.val ⊗ₖ A ∧
    conjN cz (A ⊗ₖ ground.val) = A ⊗ₖ ground.val := by
  constructor <;> ext i j <;> rw [cz_entry] <;>
    by_cases hi : i = (1,1) <;> by_cases hj : j = (1,1) <;>
    simp [phase,hi,hj,ground,basisP_eq,Matrix.single_apply]

theorem cz_moves : conjN cz (plus.val ⊗ₖ plus.val) ≠ plus.val ⊗ₖ plus.val := by
  intro e
  have h := congrArg (fun A : Mat => A (0,0) (1,1)) e
  change conjN cz _ _ _ = _ at h
  rw [cz_entry] at h
  norm_num [phase,plus,Qubit.ρ_eq] at h

theorem request_moves : ∃ R ∈ requests, R (label plus plus) ≠ label plus plus := by
  obtain ⟨_,R,hr,hR⟩ := exact_pair.1 _ cz_unitary
  refine ⟨R,⟨hr,?_,?_⟩,?_⟩
  · rw [label,hR _ (PairGroup.product_mem ground_mem plus_mem),(cz_ground _).1]
  · rw [label,hR _ (PairGroup.product_mem plus_mem ground_mem),(cz_ground _).2]
  · have hp := PairGroup.product_mem plus_mem plus_mem
    rw [label,hR _ hp]
    exact fun e => cz_moves (point_inj (conj_mem cz_unitary hp) hp e)

theorem joint_matrix (x y : Space 2) :
    matrix model.tables sites 1 (joint x y) = piKron ![x.val,y.val] := by
  have h : (lastTable model.tables 0).table (joint x y) = x ⊗ₜ[ℝ] y :=
    (kronEquiv 2 2).symm_apply_apply _
  ext i j
  rw [split_entry model.tables sites h,piKron_apply,Fin.prod_univ_two]
  rfl

/-- For a set of product inputs the same implementation must fix every
member. This is equivalent to fixing each corresponding calibrated point. -/
theorem pair_iff (S : Set ι) {x y : ι → Space 2}
    (hx : ∀ i, (x i).val ∈ densities (Fin 2)) (hy : ∀ i, (y i).val ∈ densities (Fin 2))
    {D : PairFromModel.Changes} (hd : D ≤ pairChanges)
    (full : LocalUse model.tables sites 1 D standard (family 4)) :
    LocalUse model.tables sites 1 D standard (fixing S fun i => joint (x i) (y i)) ↔
      ∀ R ∈ D, ∀ i ∈ S, R (label (x i) (y i)) = label (x i) (y i) := by
  let a (i) : Fin 2 → BitMat := ![(x i).val,(y i).val]
  have ha (i j) : a i j ∈ densities (Fin 2) := by fin_cases j; exact hx i; exact hy i
  have hp (i) := PairGroup.product_mem (hx i) (hy i)
  have e (i) : matrix model.tables sites 1 (joint (x i) (y i)) = piKron (a i) :=
    joint_matrix _ _
  constructor
  · intro run R hr i hi
    have h : (0 : Fin 2) ≠ 1 := by decide
    obtain ⟨g,hg,H⟩ := run 1 h R hr
    obtain ⟨U,hu,act⟩ := exact_pair.2 R (hd hr)
    have he := H (a i) (ha i) _ (conj_mem hu (hp i)) (act _ (hp i)) _ (e i)
    rw [hg.2 i hi,e,split_product h (a i)] at he
    have he' : (x i).val ⊗ₖ (y i).val = conjN U ((x i).val ⊗ₖ (y i).val) :=
      RegisterExchange.placed_inj (a i) he
    exact (act _ (hp i)).trans (congrArg (point standard) he'.symm)
  · intro fix j hj R hr
    have k : j = 1 := by fin_cases j <;> first | rfl | contradiction
    subst j
    obtain ⟨g,hg,H⟩ := full 1 hj R hr
    refine ⟨g,⟨hg,fun i hi => ?_⟩,H⟩
    apply matrix_injective model.tables sites 1
    exact (H (a i) (ha i) _ (hp i) (fix R hr i hi) _ (e i)).trans
      ((split_product hj (a i)).symm.trans (e i).symm)

/-- The unnormalized identity is fixed by every unitary conjugation. -/
def white (k : ℕ) : Space k := ⟨1, hermitian_mem_span Matrix.isHermitian_one⟩

theorem white_fixed {k : ℕ} {g} (hg : g ∈ (family k).changes) : g (white k) = white k := by
  obtain ⟨U,hu,rfl⟩ := hg
  apply Subtype.ext
  change U * 1 * Uᴴ = 1
  rw [mul_one,mul_eq_one_comm.mp hu]

def marked (n : ℕ) (x : Space 2) : Space (size (n+1)) :=
  kronEquiv (size n) 2 (white (size n) ⊗ₜ[ℝ] x)

theorem marked_inj (n : ℕ) : Function.Injective (marked n) := by
  intro x y h
  apply Subtype.ext
  ext i j
  let p : Fin (size n) := ⟨0, Nat.pow_pos (by decide)⟩
  have e := congrArg (fun z : Space (size (n+1)) =>
    z.val (finProdFinEquiv (p,i)) (finProdFinEquiv (p,j))) h
  change kr (1 : Matrix (Fin (size n)) (Fin (size n)) ℂ) x.val _ _ =
    kr (1 : Matrix (Fin (size n)) (Fin (size n)) ℂ) y.val _ _ at e
  simpa [kr] using e

def limited (n : ℕ) := fixing Set.univ (fun _ : Unit => marked n ground)

/-- The restriction still permits appending an idle bit to any device. -/
theorem into_limited (n : ℕ) :
    Spectator.Idle model.tables n (family (size n)) (limited n) := by
  intro g hg
  obtain ⟨f,hf,e⟩ := DeviceExample.idle n g hg
  refine ⟨f,⟨hf,fun _ _ => ?_⟩,e⟩
  let K := kronEquiv (size n) 2
  apply K.symm.injective
  have h : K.symm (f (marked n ground)) =
      TensorProduct.map g LinearMap.id (K.symm (marked n ground)) := e _
  rw [h]
  simp only [marked,K,LinearEquiv.symm_apply_apply,TensorProduct.map_tmul,
    white_fixed hg,LinearMap.id_apply]

/-- Flipping just the last bit would move the protected input. -/
theorem limited_proper (n : ℕ) : ¬ (family (size (n+1))).changes ≤ (limited n).changes := by
  intro sub
  have flip : turn Qubit.σx ∈ (family 2).changes := flip_mem.1
  obtain ⟨f,hf,e⟩ := DeviceExample.tensor_control (family (size n)).changes.one_mem flip
  have fix : f (marked n ground) = marked n ground := (sub hf).2 () trivial
  apply flip_moves
  apply marked_inj n
  apply (kronEquiv (size n) 2).symm.injective
  have h := e (marked n ground)
  rw [fix] at h
  simpa only [marked,LinearEquiv.symm_apply_apply,TensorProduct.map_tmul,
    Module.End.one_apply] using h.symm

end
end Theory.RegisterControls
