import FromAxioms.BroadcastBasis
import FromAxioms.StateAutomorphisms

/-!
# From broadcasting to exact cloning of pure states

Each pure marginal confines the joint output to its one-dimensional
local support. Together the two support constraints fix the product state.
-/

namespace FromAxioms.Broadcast
noncomputable section
open Matrix Choi QuantumChannels QuantumCode Composite
open scoped ComplexOrder Kronecker
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] {A B T L : Matrix n n ℂ}
open StateAutomorphisms Universal

theorem supported {P M : Matrix n n ℂ} (hm : M ∈ densities n) (hp : P.IsHermitian)
    (he : P*P = P) (hr : (P*M).trace = 1) : P * M = M := by
  have h := posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,he,sub_self,sub_zero] at h
  have hz := Capacity.mul_eq_zero_of_trace_mul_eq_zero M (1-P) hm.1 h (by
    rw [trace_mul_comm,Matrix.sub_mul,Matrix.one_mul,trace_sub,hr,hm.2,sub_self])
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at hz

theorem product {Φ : Choi.Map n (n × n)} (hc : IsChannel Φ) {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (h : Copies Φ (ketbra v v)) :
    Φ (ketbra v v) = ketbra v v ⊗ₖ ketbra v v := by
  let P := ketbra v v
  let M := Φ P
  have hp : P ∈ densities n := ketbra_mem hv
  have he : P*P = P := by unfold P;rw [ketbra_mul_ketbra,hv,one_smul]
  have hm : M ∈ densities (n × n) := by
    refine ⟨?_,(hc.tp P).trans hp.2⟩
    obtain ⟨K,_,hk⟩ := hc.kraus
    unfold M
    rw [hk]
    exact evolve_pos K hp.1
  have hb : ptraceB M = P := h.1
  have ha : ptraceA M = P := h.2
  have hl : left P * M = M := by
    apply supported hm
    · rw [IsHermitian,left,conjTranspose_kronecker,hp.1.isHermitian.eq,conjTranspose_one]
    · rw [left,← mul_kronecker_mul,he,Matrix.one_mul]
    · rw [← ptraceB_trace,left_mul,hb,he,hp.2]
  have hr : right P * M = M := by
    apply supported hm
    · rw [IsHermitian,right,conjTranspose_kronecker,hp.1.isHermitian.eq,conjTranspose_one]
    · rw [right,← mul_kronecker_mul,he,Matrix.one_mul]
    · rw [← ptraceA_trace,right_mul,ha,he,hp.2]
  have hs : P ⊗ₖ P * M = M := by
    have h₁ : left P * right P = P ⊗ₖ P := by
      rw [left,right,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [← h₁,Matrix.mul_assoc,hr,hl]
  have ht := Capacity.mul_eq_zero_of_trace_mul_eq_zero (1-M) (P ⊗ₖ P)
    (complement_density hm) (hp.1.kronecker hp.1) (by
      rw [trace_mul_comm,Matrix.mul_sub,Matrix.mul_one,hs,trace_sub,trace_kronecker,
        hp.2,hm.2,mul_one,sub_self])
  rw [Matrix.mul_sub,Matrix.mul_one,hs,sub_eq_zero] at ht
  exact ht.symm

omit [DecidableEq n] in
theorem pure_commute {v w : n → ℂ} (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hne : ketbra v v ≠ ketbra w w) :
    Commute (ketbra v v) (ketbra w w) ↔ star v ⬝ᵥ w = 0 := by
  constructor
  · intro h
    by_contra h₀
    have h₁ : star w ⬝ᵥ v ≠ 0 := by rw [star_dotProduct];exact star_ne_zero.mpr h₀
    apply hne
    apply smul_right_injective _ (mul_ne_zero h₀ h₁)
    have he : ketbra v v * ketbra w w * ketbra v v =
        ketbra w w * ketbra v v * ketbra w w := by
      have a : ketbra v v * ketbra v v = ketbra v v := by rw [ketbra_mul_ketbra,hv,one_smul]
      have b : ketbra w w * ketbra w w = ketbra w w := by rw [ketbra_mul_ketbra,hw,one_smul]
      rw [Matrix.mul_assoc,h.eq.symm,← Matrix.mul_assoc,a,
        Matrix.mul_assoc,b]
    simp only [ketbra_mul_ketbra,Matrix.smul_mul,smul_smul] at he
    rwa [mul_comm (star w ⬝ᵥ v)] at he
  · intro h
    have h' : star w ⬝ᵥ v = 0 := by rw [star_dotProduct,h,star_zero]
    show _ * _ = _ * _
    rw [ketbra_mul_ketbra,ketbra_mul_ketbra,h,h',zero_smul,zero_smul]


/-- A single channel produces the tensor square of every state in
the list exactly when different rays are mutually orthogonal. -/
theorem no_cloning {ι : Type v} [Fintype ι] (v : ι → n → ℂ)
    (hv : ∀ i, star (v i) ⬝ᵥ v i = 1) :
    (∃ Φ : Choi.Map n (n × n), IsChannel Φ ∧
      ∀ i, Φ (ketbra (v i) (v i)) = ketbra (v i) (v i) ⊗ₖ ketbra (v i) (v i)) ↔
    ∀ i j, ketbra (v i) (v i) ≠ ketbra (v j) (v j) → star (v i) ⬝ᵥ v j = 0 := by
  let F := fun i => ketbra (v i) (v i)
  have e := no_broadcasting F (fun i => ketbra_posSemidef (v i))
  constructor
  · rintro ⟨Φ,hc,h⟩
    have hb : Broadcastable F := by
      refine ⟨Φ,hc,fun i => ?_⟩
      unfold Copies F
      rw [h,ptraceB_kronecker,ptraceA_kronecker,ketbra_trace,hv,one_smul]
      exact ⟨rfl,rfl⟩
    exact fun i j hn => (pure_commute (hv i) (hv j) hn).mp (e.mp hb i j)
  · intro h
    have hb : Broadcastable F := by
      apply e.mpr
      intro i j
      by_cases hn : F i = F j
      · rw [hn]
      exact (pure_commute (hv i) (hv j) hn).mpr (h i j hn)
    obtain ⟨Φ,hc,hh⟩ := hb
    exact ⟨Φ,hc,fun i => product hc (hv i) (hh i)⟩


end
end FromAxioms.Broadcast
