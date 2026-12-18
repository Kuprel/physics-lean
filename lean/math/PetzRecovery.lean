import math.PetzEquality

/-!
# Recovery for a channel with Kraus operators

On the support of the output reference, the canonical Petz map preserves
trace. The square-root identity and the Schwarz inequality imply that its
output dominates the input. The traces then give equality.
-/
namespace Theory.Petz
open Matrix QuantumChannels RelativeEntropy
open scoped ComplexOrder
noncomputable section

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
  {ρ σ : Matrix n n ℂ} {K : ι → Matrix m n ℂ}

/-- The Petz map, with inverse square roots set to zero on the kernel. -/
def recover (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ) (T : Matrix m m ℂ) :=
  root σ * pull K (inverseRoot (evolve K σ) * T * inverseRoot (evolve K σ)) * root σ

def operators (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ) (i : ι) :=
  root σ * (K i)ᴴ * inverseRoot (evolve K σ)

theorem evolve_operators (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ) (T : Matrix m m ℂ) :
    evolve (operators K σ) T = recover K σ T := by
  simp only [evolve,operators,recover,pull,conjTranspose_mul,root_star,inverseRoot_star,
    conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem operators_sum (K : ι → Matrix m n ℂ) (hq : σ.PosSemidef) :
    ∑ i, (operators K σ i)ᴴ * operators K σ i = projection (evolve K σ) := by
  rw [← inverse_sandwich (evolve_pos K hq)]
  conv_rhs => enter [1,2]; rw [evolve]
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [operators,conjTranspose_mul,root_star,inverseRoot_star,conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (root σ),root_sq hq]

theorem recover_trace (K : ι → Matrix m n ℂ) (hq : σ.PosSemidef) (T : Matrix m m ℂ) :
    (recover K σ T).trace = (T * projection (evolve K σ)).trace := by
  have e := pairing (operators K σ) T 1
  simpa only [Matrix.mul_one,evolve_operators,pull,operators_sum K hq] using e

theorem dominates (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ)
    (he : relativeEntropy (evolve K ρ) (evolve K σ) = relativeEntropy ρ σ) :
    (recover K σ (evolve K ρ) - ρ).PosSemidef := by
  let B := root (evolve K ρ) * inverseRoot (evolve K σ)
  have e : pull K B * root σ = root ρ := intertwine hk hp hq hs he
  have eq : Bᴴ * B = inverseRoot (evolve K σ) * evolve K ρ * inverseRoot (evolve K σ) := by
    unfold B
    rw [conjTranspose_mul,inverseRoot_star,root_star,← Matrix.mul_assoc,
      Matrix.mul_assoc (inverseRoot _),root_sq (evolve_pos K hp)]
  have a : root σ * ((pull K B)ᴴ * pull K B) * root σ = ρ := by
    have w : root σ * (pull K B)ᴴ = root ρ := by
      simpa only [conjTranspose_mul,root_star] using congrArg conjTranspose e
    rw [← Matrix.mul_assoc,w,Matrix.mul_assoc,e,root_sq hp]
  have h := (schwarz hk B).conjTranspose_mul_mul_same (root σ)
  rw [root_star,Matrix.mul_sub,Matrix.sub_mul,a,eq] at h
  exact h

theorem recover_of_eq (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ)
    (he : relativeEntropy (evolve K ρ) (evolve K σ) = relativeEntropy ρ σ) :
    recover K σ (evolve K ρ) = ρ := by
  apply sub_eq_zero.mp
  apply (dominates hk hp hq hs he).trace_eq_zero_iff.mp
  rw [trace_sub,recover_trace K hq,support_mul (evolve_pos K hp) (evolve_pos K hq)
    (support_evolve K hs),evolve,trace_sum,Locc.trace_kraus_rect K ρ hk,sub_self]

theorem recover_reference (hk : ∑ i, (K i)ᴴ * K i = 1) (hq : σ.PosSemidef) :
    recover K σ (evolve K σ) = σ := by
  apply recover_of_eq hk hq hq (fun _ _ h => h)
  rw [RelativeEntropy.self,RelativeEntropy.self]

end
end Theory.Petz
