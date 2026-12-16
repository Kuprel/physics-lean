import FromAxioms.SchmidtArea

/-!
# Uniform area criterion for a cut and its complement

For a normalized ground vector ψ and a linear filter K assume Kψ = ψ
and contraction by δ on ψᗮ. Only the images of the Schmidt product
vectors must have rank at most D. If √D δ < 1 the entropy bound below
does not involve either Hilbert-space dimension. The construction of K
from a local Hamiltonian is a separate problem.
-/
namespace FromAxioms.SchmidtArea
open Real
open scoped InnerProductSpace
noncomputable section
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {r : ι → ℝ} {e : ι → H} {δ : ℝ}

theorem unit (he : Orthonormal ℂ e) (hr : ∀ i, 0 ≤ r i) (hn : ∑ i, (r i)^2 = 1) :
    ‖ket e r‖ = 1 := by
  have h : ‖ket e r‖^2 = 1 := by
    rw [ket,pythagoras he]
    simpa only [Complex.norm_real,Real.norm_of_nonneg (hr _)] using! hn
  nlinarith [norm_nonneg (ket e r)]

theorem image (he : Orthonormal ℂ e) (hr : ∀ i, 0 ≤ r i)
    (hn : ∑ i, (r i)^2 = 1) (hd : 0 ≤ δ)
    (K : H →ₗ[ℂ] H) (fix : K (ket e r) = ket e r)
    (contract : ∀ x, ⟪ket e r,x⟫_ℂ = 0 → ‖K x‖ ≤ δ*‖x‖) (i : ι) :
    ‖K (e i)‖ ≤ r i + δ := by
  let ψ := ket e r
  let y := (r i : ℂ) • ψ
  have hu : ‖ψ‖ = 1 := unit he hr hn
  have hp : ⟪ψ,ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  have hv : ⟪ψ,e i⟫_ℂ = ↑(r i) := by
    unfold ψ
    rw [ket,he.inner_left_fintype,Complex.conj_ofReal]
  have hy : ‖y‖ = r i := by
    unfold y
    rw [norm_smul,hu,mul_one,Complex.norm_real,Real.norm_of_nonneg (hr i)]
  have h : ⟪ψ,e i - y⟫_ℂ = 0 := by
    unfold y
    rw [inner_sub_right,hv,inner_smul_right,hp,mul_one,sub_self]
  have hx : ‖e i - y‖ ≤ 1 := by
    have hs := norm_sub_sq (𝕜:=ℂ) (e i) y
    have hi : ⟪e i,y⟫_ℂ = (r i : ℂ)*(r i : ℂ) := by
      unfold y ψ ket
      rw [inner_smul_right,he.inner_right_fintype]
    rw [he.norm_eq_one,hy,hi,← Complex.ofReal_mul] at hs
    change ‖e i-y‖^2 = 1^2-2*(r i*r i)+(r i)^2 at hs
    nlinarith [sq_nonneg (r i)]
  have bound := (contract _ h).trans (mul_le_of_le_one_right hd hx)
  have ky : K y = y := by unfold y ψ; rw [map_smul,fix]
  rw [map_sub,ky] at bound
  linarith [norm_sub_norm_le (K (e i)) y]

theorem area (he : Orthonormal ℂ e) (hr : ∀ i, 0 ≤ r i)
    (hn : ∑ i, (r i)^2 = 1) (hd : 0 ≤ δ)
    (K : H →ₗ[ℂ] H) (fix : K (ket e r) = ket e r)
    (contract : ∀ x, ⟪ket e r,x⟫_ℂ = 0 → ‖K x‖ ≤ δ*‖x‖)
    {D : ℕ} (hp : 0 < D) (rank : ∀ i, Rank e D (K (e i))) (gap : √(D:ℝ)*δ < 1) :
    entropy r ≤ 2*log (√(D:ℝ)/(1-√(D:ℝ)*δ)) := by
  have eq : traceTest e (K (ket e r)) = ↑(∑ i, r i) := by
    rw [fix,traceTest,sum_inner,ket,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => he.inner_right_fintype _ i
  have h : (∑ i, r i) ≤ ∑ i, r i * (√(D:ℝ) * (r i + δ)) := by
    have en := congrArg norm eq
    rw [Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hr i)] at en
    rw [← en,traceTest,ket,map_sum,inner_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hr i)]
    exact mul_le_mul_of_nonneg_left ((test_rank (rank i)).trans (mul_le_mul_of_nonneg_left
      (image he hr hn hd K fix contract i) (Real.sqrt_nonneg _))) (hr i)
  have hf (i : ι) : r i * (√(D:ℝ)*(r i + δ)) = (r i)^2 * √(D:ℝ) + r i * (√(D:ℝ)*δ) := by ring
  simp_rw [hf,Finset.sum_add_distrib,← Finset.sum_mul,hn] at h
  have pos := sub_pos.mpr gap
  exact ent_bound hr hn (by positivity) ((le_div_iff₀ pos).mpr (by linarith))
end
end FromAxioms.SchmidtArea
