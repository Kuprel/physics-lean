import FromAxioms.ConditionalChoi

/-!
# From conditional positivity to the Lindblad form

Subtract the row and column through one diagonal index of the Choi
matrix. The remaining positive part supplies the jump operators.
The two removed terms are left and right multiplication. Trace
preservation determines their Hermitian part.
-/

namespace FromAxioms.Lindblad
noncomputable section
open Matrix QuantumChannels QuantumCode Choi Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius ComplexOrder
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

def pivot (a : n) : Mat (n × n) :=
  Matrix.of fun i j => if j = (a,a) then (if i.1 = i.2 then 1 else 0) else 0

theorem pivot_left (a : n) (M : Mat (n × n)) (i j : n × n) :
    (pivot a * M) i j = if i.1 = i.2 then M (a,a) j else 0 := by
  simp [Matrix.mul_apply,pivot,ite_mul]

theorem pivot_right (a : n) (M : Mat (n × n)) (i j : n × n) :
    (M * (pivot a)ᴴ) i j = if j.1 = j.2 then M i (a,a) else 0 := by
  by_cases hj : j.1 = j.2 <;> simp [Matrix.mul_apply,pivot,apply_ite,hj]

theorem cut (a : n) : (1 - pivot a) * J (1 : Op n) = 0 := by
  rw [sub_mul,one_mul,sub_eq_zero]
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [pivot_left]
  change single i j (1:ℂ) b c = if i = b then single a j (1:ℂ) a c else 0
  simp [single_apply,ite_and]

def drift (K : Mat n) : Choi.Map n n where
  toFun X := K * X + X * Kᴴ
  map_add' _ _ := by simp only [mul_add,add_mul]; abel
  map_smul' _ _ := by simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

def readColumn (a : n) (M : Mat (n × n)) : Mat n :=
  Matrix.of fun b i => M (i,b) (a,a)

theorem drift_choi (a : n) (M : Mat (n × n)) :
    Choi.matrix (drift (readColumn a M)) =
      M * (pivot a)ᴴ + (M * (pivot a)ᴴ)ᴴ := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [Matrix.add_apply,conjTranspose_apply,pivot_right,pivot_right]
  change (readColumn a M * single i j (1:ℂ) + single i j (1:ℂ) * (readColumn a M)ᴴ : Mat n) b c = _
  by_cases h : i = b <;> by_cases g : j = c <;>
    simp [Matrix.mul_apply,readColumn,single_apply,h,g]

theorem split_matrix {M : Mat n} (h : M.IsHermitian) (W : Mat n) :
    let B := (M - (1/2:ℝ) • (W*M)) * Wᴴ
    M = (1-W) * M * (1-W)ᴴ + (B + Bᴴ) := by
  dsimp only
  simp only [conjTranspose_mul,conjTranspose_sub,conjTranspose_smul,star_trivial,
    conjTranspose_conjTranspose,h.eq,conjTranspose_one,sub_mul,mul_sub,one_mul,mul_one,
    Matrix.smul_mul,Matrix.mul_assoc]
  module


theorem ExponentialChannels.split [Nonempty n] {L : Op n} (h : ExponentialChannels L) :
    ∃ (d : ℕ) (V : Fin d → Mat n) (K : Mat n), ∀ X, L X = evolve V X + (K*X + X*Kᴴ) := by
  let a := Classical.arbitrary n
  let W := pivot a
  let M := J L
  let C := (1-W) * M * (1-W)ᴴ
  let K := readColumn a (M - (1/2:ℝ) • (W*M))
  obtain ⟨D,hD⟩ := thin (show C.PosSemidef from h.conditional _ (cut a))
  let V : Fin C.rank → Mat n := fun t => Matrix.of fun b i => D (i,b) t
  have e : Choi.matrix (operation V) = C := by
    rw [factor]
    exact hD.symm
  have he : L.toLinearMap = operation V + drift K := by
    apply Choi.injective
    change M = Choi.matrix (operation V) + Choi.matrix (drift K)
    rw [e,drift_choi]
    exact split_matrix h.hermitian W
  exact ⟨_,V,K,fun X => DFunLike.congr_fun he X⟩

variable {ι : Type*} [Fintype ι]

def loss (V : ι → Mat n) := ∑ i, (V i)ᴴ * V i

omit [DecidableEq n] in
theorem trace_evolve (V : ι → Mat n) (X : Mat n) :
    (evolve V X).trace = (loss V * X).trace := by
  rw [evolve,loss,Matrix.sum_mul,trace_sum,trace_sum]
  exact Finset.sum_congr rfl fun _ _ => trace_mul_cycle _ _ _

theorem balance {L : Op n} {V : ι → Mat n} {K : Mat n}
    (he : ∀ X, L X = evolve V X + (K*X + X*Kᴴ))
    (ht : ∀ X, (L X).trace = 0) : loss V + K + Kᴴ = 0 := by
  have h (X : Mat n) : (X * (loss V + K + Kᴴ)).trace = 0 := by
    rw [trace_mul_comm,add_mul,add_mul,trace_add,trace_add,← trace_evolve,trace_mul_comm Kᴴ]
    simpa only [he,trace_add,add_assoc] using ht X
  ext i j
  simpa [trace_single_mul] using h (single j i 1)


def effective (H : Mat n) (V : ι → Mat n) :=
  (-Complex.I) • H - (1/2:ℂ) • loss V

def rhs (H : Mat n) (V : ι → Mat n) (X : Mat n) :=
  -Complex.I • (H*X - X*H) + evolve V X - (1/2:ℂ) • (loss V * X + X * loss V)

def GKSL (L : Op n) :=
  ∃ (d : ℕ) (H : Mat n) (V : Fin d → Mat n), H.IsHermitian ∧ ∀ X, L X = rhs H V X

omit [DecidableEq n] in
theorem adjoint {H : Mat n} (hh : H.IsHermitian) (V : ι → Mat n) :
    (effective H V)ᴴ = Complex.I • H - (1/2:ℂ) • loss V := by
  simp [effective,loss,conjTranspose_sum,hh.eq]

omit [DecidableEq n] in
theorem standard {H : Mat n} (hh : H.IsHermitian) (V : ι → Mat n) (X : Mat n) :
    rhs H V X = evolve V X + (effective H V * X + X * (effective H V)ᴴ) := by
  rw [adjoint hh]
  simp only [rhs,effective,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  module

omit [DecidableEq n] in
theorem recover_hamiltonian (V : ι → Mat n) (K : Mat n) (hb : loss V + K + Kᴴ = 0) :
    ∃ H : Mat n, H.IsHermitian ∧ effective H V = K := by
  let H := (Complex.I/2) • (K - Kᴴ)
  have hh : H.IsHermitian := by
    unfold H IsHermitian
    simp
    module
  refine ⟨H,hh,?_⟩
  have he : loss V = -(K+Kᴴ) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc];exact hb)
  rw [effective,he]
  unfold H
  rw [smul_smul,show -Complex.I * (Complex.I/2) = (1/2:ℂ) by
    rw [← mul_div_assoc,neg_mul,Complex.I_mul_I,neg_neg]]
  module

theorem necessity [Nonempty n] {L : Op n} (h : ExponentialChannels L) : GKSL L := by
  obtain ⟨d,V,K,hk⟩ := h.split
  obtain ⟨H,hh,he⟩ := recover_hamiltonian V K (balance hk h.traceless)
  exact ⟨d,H,V,hh,fun X => by rw [standard hh,he,hk]⟩


end
end FromAxioms.Lindblad
