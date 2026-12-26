import math.BoundaryRelativeEntropy

/-!
# When a single pair tests boundary recovery

A pure probe and a faithful reference can determine correctability by a
single comparison of bulk and boundary relative entropies. A degeneracy
or a missing amplitude lets a two-outcome dephasing channel preserve
both test states while destroying coherences. Thus an erased qubit
already detects every obstruction to universality.
-/

namespace Theory.HolographicCode
noncomputable section
open Matrix Universal QuantumCode QuantumChannels ComplementRecovery RelativeEntropy
  StrongSubadditivity CyclicChannel
open scoped ComplexOrder

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  {P γ : Matrix K K ℂ} {v u : K → ℂ}

/-- Compare a fixed pair on all encodings with only a two-dimensional
erased register and a retained register of the original size. -/
def TestsRecovery (P γ : Matrix K K ℂ) : Prop :=
  ∀ V : Matrix (Bool × K) K ℂ, Vᴴ * V = 1 →
    relativeEntropy (kept V P) (kept V γ) = relativeEntropy P γ → Reconstructs V

/-- A proper common reducing projection makes the two tests blind
to erasing the off-diagonal blocks. -/
theorem dephasing (hstar : Pᴴ = P) (hsq : P * P = P) (hne : P ≠ 0) (hproper : P ≠ 1) :
    ∃ V : Matrix (Bool × K) K ℂ, Vᴴ * V = 1 ∧ ¬ Reconstructs V ∧
      ∀ T, P * T = T * P → kept V T = T := by
  let L : Bool → Matrix K K ℂ := fun i => if i then P else 1 - P
  have comp : (∑ i, (L i)ᴴ * L i) = 1 := by
    simp only [L,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,conjTranspose_sub,
      conjTranspose_one,hstar,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hsq]
    abel
  let V := Stinespring.stack L
  have iso : Vᴴ * V = 1 := (Stinespring.dilation (channel comp) rfl).isometry
  refine ⟨V,iso,?_,?_⟩
  · intro h
    obtain ⟨τ,hτ⟩ := (wedge iso).mp h
    have e : Pᴴ * P = τ true true • (1 : Matrix K K ℂ) := private_iff.mp hτ true true
    rw [hstar,hsq] at e
    have k : τ true true • P = (1 : ℂ) • P := by
      calc
        _ = (τ true true • (1 : Matrix K K ℂ)) * P := by rw [Matrix.smul_mul,Matrix.one_mul]
        _ = _ := by rw [← e,hsq,one_smul]
    have t := (smul_left_injective ℂ hne) k
    exact hproper (by rw [e,t,one_smul])
  intro T h
  have r : kept V T = evolve L T := (Stinespring.dilation (channel comp) rfl).discard T
  rw [r,evolve,Fintype.sum_bool]
  simp only [L,ite_true,Bool.false_eq_true,ite_false,conjTranspose_sub,conjTranspose_one,hstar,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h,Matrix.mul_assoc,hsq]
  abel

omit [Nonempty K] in
private theorem orthogonal_projection (hg : γ.IsHermitian) (hn : star v ⬝ᵥ v = 1)
    (hu : u ≠ 0) (orth : star u ⬝ᵥ v = 0) {a : ℝ} (eig : γ *ᵥ u = (a : ℂ) • u) :
    ∃ P : Matrix K K ℂ, Pᴴ = P ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      P * γ = γ * P ∧ P * ketbra v v = ketbra v v * P := by
  let c := star u ⬝ᵥ u
  have cn : c ≠ 0 := fun h => hu (dotProduct_star_self_eq_zero.mp h)
  have cs : star c = c := (Matrix.star_dotProduct u u).symm
  let Q := c⁻¹ • ketbra u u
  have self : Qᴴ = Q := by
    rw [show Q = c⁻¹ • ketbra u u from rfl,conjTranspose_smul,ketbra_conjTranspose,star_inv₀,cs]
  have own : Q *ᵥ u = u := by
    rw [show Q = c⁻¹ • ketbra u u from rfl,smul_mulVec,ketbra_mulVec,inv_smul_smul₀ cn]
  have other : Q *ᵥ v = 0 := by
    rw [show Q = c⁻¹ • ketbra u u from rfl,smul_mulVec,ketbra_mulVec,orth,zero_smul,smul_zero]
  have act : γ * Q = (a : ℂ) • Q := by
    rw [show Q = c⁻¹ • ketbra u u from rfl,Matrix.mul_smul,ketbra,mul_vecMulVec,eig,
      smul_vecMulVec,smul_comm]
  have off : Q * ketbra v v = 0 := by rw [ketbra,mul_vecMulVec,other,zero_vecMulVec]
  refine ⟨Q,self,?_,?_,?_,?_,?_⟩
  · rw [show Q = c⁻¹ • ketbra u u from rfl,Matrix.smul_mul,Matrix.mul_smul,
      ketbra_mul_ketbra,inv_smul_smul₀ cn]
  · intro z
    rw [z,zero_mulVec] at own
    exact hu own.symm
  · intro h
    rw [h,Matrix.one_mulVec] at other
    simp [other] at hn
  · have e := congrArg conjTranspose act
    rw [conjTranspose_mul,self,hg.eq,conjTranspose_smul,self,Complex.star_def,
      Complex.conj_ofReal] at e
    exact e.trans act.symm
  have e := congrArg conjTranspose off
  rw [conjTranspose_mul,self,ketbra_conjTranspose,conjTranspose_zero] at e
  exact off.trans e.symm

/-- Any eigenvector orthogonal to the probe gives a specific failing
encoding. Even the two matrices themselves survive unchanged. -/
theorem blind_spot (hg : γ.IsHermitian) (hn : star v ⬝ᵥ v = 1)
    (hu : u ≠ 0) (orth : star u ⬝ᵥ v = 0) {a : ℝ} (eig : γ *ᵥ u = (a : ℂ) • u) :
    ∃ V : Matrix (Bool × K) K ℂ, Vᴴ * V = 1 ∧ ¬ Reconstructs V ∧
      kept V γ = γ ∧ kept V (ketbra v v) = ketbra v v := by
  obtain ⟨P,s,p,n,k,c,d⟩ := orthogonal_projection hg hn hu orth eig
  obtain ⟨V,i,r,h⟩ := dephasing s p n k
  exact ⟨V,i,r,h _ c,h _ d⟩

theorem sees_eigenvectors (hg : γ.IsHermitian) (hn : star v ⬝ᵥ v = 1)
    (h : TestsRecovery (ketbra v v) γ) (hu : u ≠ 0) {a : ℝ} (eig : γ *ᵥ u = (a : ℂ) • u) :
    star u ⬝ᵥ v ≠ 0 := by
  intro z
  obtain ⟨V,i,r,c,d⟩ := blind_spot hg hn hu z eig
  exact r (h V i (by rw [c,d]))


/-- Every eigenvector has nonzero overlap with the probe. -/
def Visible (γ : Matrix K K ℂ) (v : K → ℂ) : Prop :=
  ∀ u : K → ℂ, u ≠ 0 → ∀ a : ℝ, γ *ᵥ u = (a : ℂ) • u → star u ⬝ᵥ v ≠ 0

omit [Nonempty K] in
theorem visible_diagonal {w : K → ℝ} (h : Visible (diagR w) v) :
    Function.Injective w ∧ ∀ i, v i ≠ 0 := by
  let e := fun i : K => (Pi.single i (1 : ℂ) : K → ℂ)
  have he (i : K) : diagR w *ᵥ e i = (w i : ℂ) • e i := by
    funext j
    by_cases k : j = i <;> simp [diagR,mulVec_diagonal,e,k]
  have read (i : K) : star (e i) ⬝ᵥ v = v i := by
    simp [dotProduct,e,Pi.single_apply,ite_mul,apply_ite]
  have all (i : K) : v i ≠ 0 := by
    rw [← read i]
    exact h _ (by intro z; simpa [e] using congrFun z i) _ (he i)
  refine ⟨?_,all⟩
  intro i j eq
  by_contra ne
  let u := star (v j) • e i - star (v i) • e j
  have hu : u ≠ 0 := by
    intro z
    have a := congrFun z i
    simp [u,e,ne,all] at a
  have eig : diagR w *ᵥ u = (w i : ℂ) • u := by
    simp only [u,mulVec_sub,mulVec_smul,he,eq,smul_sub]
    rw [smul_comm (star _),smul_comm (star _)]
  apply h u hu _ eig
  simp only [u,star_sub,star_smul,star_star,sub_dotProduct,smul_dotProduct,read,
    smul_eq_mul,mul_comm,sub_self]

omit [Nonempty K] in
/-- The spectral condition is sufficient for cyclicity in any basis. -/
theorem cyclic_of_visible (hg : γ.IsHermitian) (h : Visible γ v) :
    Cyclic γ (ketbra v v) := by
  let U : Matrix K K ℂ := hg.eigenvectorUnitary
  let w := hg.eigenvalues
  let M := diagR w
  have orth : Uᴴ * U = 1 := Unitary.coe_star_mul_self hg.eigenvectorUnitary
  have unit : U * Uᴴ = 1 := Unitary.coe_mul_star_self hg.eigenvectorUnitary
  have eig : γ * U = U * M := by
    rw [show γ = U * M * Uᴴ from hg.spectral_theorem,Matrix.mul_assoc _ Uᴴ,orth,Matrix.mul_one]
  have hvis : Visible (diagR w) (Uᴴ *ᵥ v) := by
    intro x hx a eq
    have ne : U *ᵥ x ≠ 0 := by
      intro e
      apply hx
      rw [← Matrix.one_mulVec x,← orth,← mulVec_mulVec,e,mulVec_zero]
    have e : γ *ᵥ (U *ᵥ x) = (a : ℂ) • (U *ᵥ x) := by
      rw [mulVec_mulVec,eig,← mulVec_mulVec,show M *ᵥ x = _ from eq,mulVec_smul]
    have s := h _ ne _ e
    rwa [Matrix.star_mulVec,← dotProduct_mulVec] at s
  obtain ⟨hw,hv⟩ := visible_diagonal hvis
  have cyc : Cyclic M (ketbra (Uᴴ *ᵥ v) (Uᴴ *ᵥ v)) :=
    diagonal_cyclic (Complex.ofReal_injective.comp hw) (fun i => by
      rw [ketbra_apply]
      exact mul_ne_zero (hv i) (star_ne_zero.mpr (hv i)))
  have kv : ketbra (Uᴴ *ᵥ v) (Uᴴ *ᵥ v) = Uᴴ * ketbra v v * U := by
    rw [ketbra,ketbra,mul_vecMulVec,vecMulVec_mul,Matrix.star_mulVec,conjTranspose_conjTranspose]
  have power (n : ℕ) : U * M ^ n = γ ^ n * U := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,← eig,← Matrix.mul_assoc]
  intro D z
  have du : D * U = 0 := by
    apply cyc
    intro n
    rw [kv,Matrix.mul_assoc D,← Matrix.mul_assoc U,power,
      Matrix.mul_assoc (γ ^ _),← Matrix.mul_assoc U,← Matrix.mul_assoc U,unit,Matrix.one_mul,
      ← Matrix.mul_assoc (γ ^ _),← Matrix.mul_assoc D,z,Matrix.zero_mul]
  rw [← Matrix.mul_one D,← unit,← Matrix.mul_assoc,du,Matrix.zero_mul]

/-- A pair works universally iff the pure vector sees every eigenvector
of the reference. The forward proof uses only a two-outcome erasure.
The reverse direction works for erased regions of arbitrary finite size. -/
theorem test_iff_visible (hg : γ.PosSemidef) (hf : Supported 1 γ)
    (hn : star v ⬝ᵥ v = 1) : TestsRecovery (ketbra v v) γ ↔ Visible γ v := by
  constructor
  · intro h u hu a e
    exact sees_eigenvectors hg.isHermitian hn h hu e
  intro h V hv
  exact (cyclic_iff hv hg hf hn (cyclic_of_visible hg.isHermitian h)).mp

theorem diagonal_test {w : K → ℝ} (hg : (diagR w).PosSemidef) (hf : Supported 1 (diagR w))
    (hn : star v ⬝ᵥ v = 1) :
    TestsRecovery (ketbra v v) (diagR w) ↔ Function.Injective w ∧ ∀ i, v i ≠ 0 := by
  refine ⟨fun h => visible_diagonal ((test_iff_visible hg hf hn).mp h),?_⟩
  rintro ⟨hw,hv⟩ V iso
  have cyc : Cyclic (diagR w) (ketbra v v) :=
    diagonal_cyclic (Complex.ofReal_injective.comp hw) (fun i => by
      rw [ketbra_apply]
      exact mul_ne_zero (hv i) (star_ne_zero.mpr (hv i)))
  exact (cyclic_iff iso hg hf hn cyc).mp


/-- Success as a universal test even for a one-qubit erasure implies
the same criterion for arbitrary finite retained and erased dimensions. -/
theorem test_all {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (hg : γ.PosSemidef) (hf : Supported 1 γ) (hn : star v ⬝ᵥ v = 1)
    (h : TestsRecovery (ketbra v v) γ) {V : Matrix (A × B) K ℂ} (hv : Vᴴ * V = 1) :
    relativeEntropy (kept V (ketbra v v)) (kept V γ) = relativeEntropy (ketbra v v) γ ↔
      Reconstructs V :=
  cyclic_iff hv hg hf hn (cyclic_of_visible hg.isHermitian ((test_iff_visible hg hf hn).mp h))

/-- Failing the spectral test has a stronger witness than a coincidental
equality of two scalar divergences. The two tested states are fixed. -/
theorem failure {w : K → ℝ} (hg : (diagR w).IsHermitian) (hn : star v ⬝ᵥ v = 1)
    (bad : ¬ (Function.Injective w ∧ ∀ i, v i ≠ 0)) :
    ∃ V : Matrix (Bool × K) K ℂ, Vᴴ * V = 1 ∧ ¬ Reconstructs V ∧
      kept V (diagR w) = diagR w ∧ kept V (ketbra v v) = ketbra v v := by
  have a : ¬Visible (diagR w) v := fun h => bad (visible_diagonal h)
  unfold Visible at a
  push Not at a
  obtain ⟨u,hu,a,e,s⟩ := a
  exact blind_spot hg hn hu s e

end
end Theory.HolographicCode
