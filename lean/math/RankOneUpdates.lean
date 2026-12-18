import math.MeasurementDisturbance
import math.StateAutomorphisms

/-!
# All updates compatible with a rank-one projective measurement

Allow a finite collection of Kraus operators in each outcome. The
conditional output then depends only on the outcome. Conversely, every
choice of output states occurs. Repeatability singles out the original
projectors, without a nondisturbance assumption.
-/
namespace Theory.SharpInstrument
open Matrix Measurement QuantumChannels StateAutomorphisms Universal
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]
  {P : I → Matrix N N ℂ} {L : I → J → Matrix N N ℂ}
local notation "M" => Matrix N N ℂ

def RankOne (P : I → M) := ∀ i, ∃ v : N → ℂ, star v ⬝ᵥ v = 1 ∧ P i = ketbra v v

omit [DecidableEq N] in
theorem prepare_branch (u v : N → ℂ) (X : M) :
    ketbra u v * X * ketbra v u = (X * ketbra v v).trace • ketbra u u := by
  rw [trace_ketbra,Matrix.mul_assoc]
  unfold ketbra
  rw [mul_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul]

open scoped Matrix.Norms.L2Operator in
theorem factor_state {τ : M} (ht : τ ∈ densities N) :
    ∃ u : N → N → ℂ, (∑ j, ketbra (u j) (u j)) = τ ∧
      ∑ j, star (u j) ⬝ᵥ u j = 1 := by
  obtain ⟨R,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.1.nonneg
  let u (j i : N) := star (R j i)
  have eq : ∑ j, ketbra (u j) (u j) = τ := by
    rw [e,Matrix.star_eq_conjTranspose]
    ext a b
    simp [Matrix.sum_apply,ketbra_apply,u,Matrix.mul_apply]
  refine ⟨u,eq,?_⟩
  simpa only [trace_sum,ketbra_trace,ht.2] using congrArg Matrix.trace eq

omit [Fintype I] in
/-- Any prescribed family of normalized output states is compatible
with the very same outcome probabilities, even for mixed outputs. -/
theorem prescribe (rank : RankOne P) (τ : I → M) (state : ∀ i, τ i ∈ densities N) :
    ∃ K : I → N → M, Sharp P K ∧
      ∀ i X, evolve (K i) X = (X * P i).trace • τ i := by
  choose v _ eq using rank
  choose u sum norm using fun i => factor_state (state i)
  refine ⟨fun i j => ketbra (u i j) (v i),?_,?_⟩
  · intro i
    simp only [ketbra_conjTranspose,ketbra_mul_ketbra,← Finset.sum_smul,norm,one_smul,eq]
  · intro i X
    simp only [evolve,ketbra_conjTranspose,prepare_branch,← Finset.smul_sum,sum,eq]

/-- Every compatible operation factors through the scalar Born weight. -/
theorem rank_one_update (h : Projective P) (rank : RankOne P) (hl : Sharp P L) (i : I) :
    evolve (L i) (P i) ∈ densities N ∧
      ∀ X : M, evolve (L i) X = (X * P i).trace • evolve (L i) (P i) := by
  obtain ⟨v,norm,e⟩ := rank i
  refine ⟨⟨evolve_pos _ (e.symm ▸ ketbra_posSemidef v),?_⟩,fun X => ?_⟩
  · rw [branch_trace hl i,h.idem,e,ketbra_trace,norm]
  have recover (j : J) : P i * (L i j)ᴴ = (L i j)ᴴ := by
    simpa only [conjTranspose_mul,(h.hermitian i).eq] using
      congrArg Matrix.conjTranspose (right_support h hl i j)
  have cut : evolve (L i) (P i * X * P i) = evolve (L i) X := by
    unfold evolve
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,right_support h hl i j,
      Matrix.mul_assoc _ (P i),recover]
  have sandwich : P i * X * P i = (X * P i).trace • P i := by
    rw [e,prepare_branch]
  rw [← cut,sandwich]
  simp only [evolve,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

/-- For rank-one projectors, repeatability alone recovers the Lüders
rule on all inputs, including those on which an outcome has probability zero. -/
theorem rank_one_repeatable (h : Projective P) (rank : RankOne P) (hl : Sharp P L) :
    Repeatable P L ↔ ∀ i X, evolve (L i) X = P i * X * P i := by
  constructor
  · intro hr i X
    obtain ⟨v,norm,e⟩ := rank i
    obtain ⟨state,formula⟩ := rank_one_update h rank hl i
    have same : evolve (L i) (P i) = ketbra v v := by
      apply eq_of_overlap_one state norm
      rw [← e,trace_mul_comm,output_support h hl hr,state.2]
    rw [formula,same,e,prepare_branch]
  · intro formula i
    apply ext_iff_trace_mul_left.mpr
    intro X
    rw [← pairing,formula,Matrix.mul_assoc,Matrix.mul_assoc,h.idem,trace_mul_comm,
      Matrix.mul_assoc,h.idem]

end
end Theory.SharpInstrument
