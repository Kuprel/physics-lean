import math.MatrixSymmetries
import math.GroupFromGenerators

/-!
# Generating unitary conjugations by opposite phases

Fix an eigenbasis of a target unitary. Removing a common phase makes
its determinant one. Its remaining diagonal is a product of gates
putting opposite phases on two levels and leaving every other level
alone. This is a finite product and does not use closure.
-/
namespace Theory.PhasePairs
noncomputable section
open Matrix QuantumOperations KadisonWigner UnitaryActions ModelOperations
open Complex (I)

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem turn_one : turn (1 : M) = 1 :=
  LinearMap.ext fun x => Subtype.ext (conjN_one x.val)

theorem turn_mul (A B : M) : turn (A * B) = turn A * turn B :=
  LinearMap.ext fun x => Subtype.ext (conjN_mul A B x.val)

theorem turn_phase {z : ℂ} (hz : ‖z‖ = 1) (A : M) : turn (z • A) = turn A :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (phase_eq hz A) x.val)

theorem cancel {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def,Complex.conj_mul',hz]; norm_num

theorem diagonal_unitary {d : Fin n → ℂ} (h : ∀ i, ‖d i‖ = 1) :
    (diagonal d)ᴴ * diagonal d = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [Matrix.mul_diagonal]
    exact cancel (h i)
  · simp [Matrix.mul_diagonal,e]

theorem spectral {U : M} (hu : Uᴴ * U = 1) :
    ∃ (W : M) (d : Fin n → ℂ), Wᴴ * W = 1 ∧ (∀ i, ‖d i‖ = 1) ∧
      U = conjN W (diagonal d) := by
  obtain ⟨S,hS,e⟩ := TwoQubitGroup.exists_hermitian_log
    (show U ∈ unitary M from ⟨hu,mul_eq_one_comm.mp hu⟩)
  refine ⟨hS.eigenvectorUnitary,fun j => Complex.exp (I * hS.eigenvalues j),
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2,fun j => ?_,?_⟩
  · simp [Complex.norm_exp]
  · rw [← e,TwoQubitGroup.exp_smul_hermitian hS]
    rfl

/-- Every unitary admits a unitary square root. This will enable
lifting transformations without knowing the orientation of a lift. -/
theorem root {U : M} (hu : Uᴴ * U = 1) : ∃ W : M, Wᴴ * W = 1 ∧ W * W = U := by
  obtain ⟨S,hS,e⟩ := TwoQubitGroup.exists_hermitian_log
    (show U ∈ unitary M from ⟨hu,mul_eq_one_comm.mp hu⟩)
  let X := (1 / 2 : ℂ) • (I • S)
  refine ⟨NormedSpace.exp X,by simpa [X] using exp_unitary hS (1/2),?_⟩
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X)]
  have : X + X = I • S := by unfold X; rw [← add_smul]; norm_num
  rw [this,e]

def pair (i j : Fin n) (z : ℂ) (k : Fin n) : ℂ :=
  if k = i then z else if k = j then star z else 1

theorem pair_norm (i j : Fin n) {z : ℂ} (hz : ‖z‖ = 1) (k) : ‖pair i j z k‖ = 1 := by
  unfold pair
  split_ifs <;> simp [hz]

theorem pair_prod {i j : Fin n} (ne : i ≠ j) {z : ℂ} (hz : ‖z‖ = 1) :
    ∏ k, pair i j z k = 1 := by
  rw [← Finset.prod_subset (show ({i,j} : Finset (Fin n)) ⊆ Finset.univ from
    Finset.subset_univ _) (by intro k _ hk; simp at hk; simp [pair,hk])]
  rw [Finset.prod_insert (by simp [ne]),Finset.prod_singleton]
  simpa [pair,Ne.symm ne,mul_comm] using cancel hz

/-- The orthonormal basis is used solely as coordinates. Its
change-of-basis operator need not itself be an available device. -/
def allows (O : Operations (Space n)) (W A : M) : Prop :=
  turn (conjN W A) ∈ O.changes

variable {O : Operations (Space n)} {W A B : Matrix (Fin n) (Fin n) ℂ}

theorem allows.one (hw : Wᴴ * W = 1) : allows O W 1 := by
  unfold allows
  rw [conjN_apply,mul_one,mul_eq_one_comm.mp hw,turn_one]
  exact O.changes.one_mem

theorem allows.mul (a : allows O W A) (b : allows O W B) (hw : Wᴴ * W = 1) :
    allows O W (A * B) := by
  unfold allows
  rw [conj_mul hw,turn_mul]
  exact O.changes.mul_mem a b

theorem allows.pow (a : allows O W A) (hw : Wᴴ * W = 1) (m : ℕ) : allows O W (A ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact allows.one hw
  | succ m ih => rw [pow_succ]; exact ih.mul a hw

theorem allows.phase (a : allows O W A) {c : ℂ} (hc : ‖c‖ = 1) : allows O W (c • A) := by
  unfold allows
  have eq : conjN W (c • A) = c • conjN W A := by
    rw [conjN_apply,conjN_apply,mul_smul_comm,smul_mul_assoc]
  rw [eq,turn_phase hc]
  exact a

def AtBasis (O : Operations (Space n)) (W : M) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ z : ℂ, ‖z‖ = 1 → allows O W (diagonal (pair i j z))

def Pairs (O : Operations (Space n)) : Prop :=
  ∀ W : M, Wᴴ * W = 1 → AtBasis O W

private theorem eliminate (hw : Wᴴ * W = 1) (gates : AtBasis O W)
    (r : Fin n) (s : Finset (Fin n)) (d : Fin n → ℂ)
    (unit : ∀ i, ‖d i‖ = 1) (det : ∏ i, d i = 1) (off : ∀ i ∉ s, i ≠ r → d i = 1) :
    allows O W (diagonal d) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have same (i) : d i = 1 := by
      by_cases h : i = r
      · subst i
        rw [Finset.prod_eq_single r (fun j _ hj => off j (by simp) hj) (by simp)] at det
        exact det
      exact off i (by simp) h
    rw [show d = fun _ => 1 from funext same,diagonal_one]
    exact allows.one hw
  | @insert i s _ ih =>
    by_cases e : i = r
    · subst i
      exact ih d unit det fun j hj ne => off j (by simp [hj,ne]) ne
    let q (k) := d k * pair i r (star (d i)) k
    have h : ‖star (d i)‖ = 1 := by simp [unit]
    have a : allows O W (diagonal q) := by
      apply ih
      · intro k
        unfold q
        rw [norm_mul,unit,pair_norm _ _ h,one_mul]
      · unfold q
        rw [Finset.prod_mul_distrib,det,pair_prod e h,one_mul]
      · intro k hk ne
        by_cases same : k = i
        · subst k
          simpa [q,pair,mul_comm] using cancel (unit i)
        simp [q,pair,ne,same,off k (by simp [same,hk]) ne]
    have b := a.mul (gates i r e _ (unit i)) hw
    have eq : (diagonal q * diagonal (pair i r (d i))) = diagonal d := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      unfold q
      rw [mul_assoc]
      by_cases h1 : k = i
      · simp only [pair,h1,ite_true,cancel (unit i),mul_one]
      by_cases h2 : k = r
      · have hz := mul_comm (d i) (star (d i)) |>.trans (cancel (unit i))
        simp only [pair,Ne.symm e,ite_false,h2,ite_true,star_star,hz,mul_one]
      simp [pair,h1,h2]
    exact eq ▸ b

/-- Diagonal gates in one fixed basis require only phase pairs
in that basis. The common phase needed to normalize the determinant
drops out of the action on states. -/
theorem AtBasis.diagonals (gates : AtBasis O W) (hn : 1 ≤ n) (hw : Wᴴ * W = 1)
    {d : Fin n → ℂ} (hd : ∀ i, ‖d i‖ = 1) : allows O W (diagonal d) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨c,hc,V,⟨_,dv⟩,e⟩ := GroupFromGenerators.phase (diagonal_unitary hd)
  have nz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have eq : diagonal (c⁻¹ • d) = V := by
    rw [diagonal_smul,e,inv_smul_smul₀ nz]
  have det : ∏ i, (c⁻¹ • d) i = 1 := by rw [← det_diagonal,eq,dv]
  have h := eliminate hw gates ⟨0,hn⟩ Finset.univ _ (fun i => by simp [hc,hd]) det (by simp)
  rw [eq] at h
  rw [e]
  exact h.phase hc

theorem generate (hn : 1 ≤ n) (gates : Pairs O) :
    (family n).changes ≤ O.changes := by
  rintro _ ⟨U,hu,rfl⟩
  obtain ⟨W,d,hw,hd,rfl⟩ := spectral hu
  exact (gates W hw).diagonals hn hw hd

end
end Theory.PhasePairs
