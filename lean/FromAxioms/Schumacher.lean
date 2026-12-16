import FromAxioms.SchumacherCode

/-!
# Schumacher coding theorem and strong converse

For each block length the code can be any pair of quantum channels
through a memory of dimension at most exp(nR). For every error tolerance
and all sufficiently large blocks, some code has entanglement fidelity
above 1 − ε if R > S. Every code has fidelity below ε if R < S.
Entropy and rates are in nats. There is no assertion at equality.
-/
namespace FromAxioms.Schumacher
noncomputable section
open Matrix Shannon QuantumChannels QuantumCode Filter Topology
variable {D K I J : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
  [Fintype I] [Fintype J]
open scoped ComplexOrder
variable {ρ : Matrix D D ℂ}

/-- Fidelity achievable at a specified block length and rate. -/
def attainable (ρ : Matrix D D ℂ) (r : ℝ) (n : ℕ) (f : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K),
    (Fintype.card K : ℝ) ≤ Real.exp (n*r) ∧ through (copies ρ n) K f

theorem direct (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {r : ℝ}
    (hr : vonNeumann 1 ρ < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ f, attainable ρ r n f ∧ 1 - ε < f := by
  rw [vonNeumann_eq_shannon 1 hρ] at hr
  let p := hρ.isHermitian.eigenvalues
  let δ := r - shannon 1 p
  have hd : 0 < δ := sub_pos.mpr hr
  have hp : ∀ x, 0 ≤ p x := hρ.eigenvalues_nonneg
  have hs : ∑ x, p x = 1 := eigen_sum hρ ht
  have hm : Tendsto (fun n => ∑ w ∈ typical p δ n, prob p w) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (concentration hp hs hd)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    exact sub_eq_of_eq_add ((normalized hs n).symm.trans
      (Finset.sum_add_sum_compl (typical p δ n) _).symm)
  filter_upwards [hm.eventually_const_lt zero_lt_one,
    (hm.pow 2).eventually_const_lt (show 1 - ε < 1 ^ 2 by linarith)] with n hn hw
  obtain ⟨f,hf,hf'⟩ := compress _ _ (Finset.nonempty_of_sum_ne_zero hn.ne')
  refine ⟨f,⟨↥(typical p δ n),inferInstance,inferInstance,?_,
    (code_iff hρ n f).mpr hf⟩,hw.trans_le hf'⟩
  rw [Fintype.card_coe]
  simpa only [δ,add_sub_cancel] using size_bound hp hs δ n

theorem finite_converse (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {r f : ℝ} {n : ℕ}
    (hf : attainable ρ r n f) (δ : ℝ) :
    let p := hρ.isHermitian.eigenvalues
    f ≤ (∑ w ∈ (typical p δ n)ᶜ, prob p w) +
      Real.exp (-(n * (vonNeumann 1 ρ - r - δ))) := by
  obtain ⟨K,_,_,hk,hf⟩ := hf
  let p := hρ.isHermitian.eigenvalues
  have hp : ∀ x, 0 ≤ p x := hρ.eigenvalues_nonneg
  have hs : ∑ x, p x = 1 := eigen_sum hρ ht
  obtain ⟨I,J,_,_,E,R,he,hr,rfl⟩ := (through_iff (hermitian _) f).mp ((code_iff hρ n f).mp hf)
  refine (bottleneck (prob_nonneg hp) (normalized hs n) he hr (typical p δ n)
    (Real.exp_pos _).le (fun x hx => (spectral_interval hx).2)).trans ?_
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,vonNeumann_eq_shannon 1 hρ]
  apply le_of_eq
  congr 1
  dsimp only [p]
  ring

theorem strong_converse (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {r : ℝ}
    (hr : r < vonNeumann 1 ρ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f, attainable ρ r n f → f < ε := by
  let δ := (vonNeumann 1 ρ - r) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hr)
  have hg : 0 < vonNeumann 1 ρ - r - δ := by unfold δ; linarith
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n * (vonNeumann 1 ρ - r - δ))))
      atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hg)
  have h := (concentration hρ.eigenvalues_nonneg (eigen_sum hρ ht) hd).add hexp
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const he] with n hn
  intro f hf
  exact lt_of_le_of_lt (finite_converse hρ ht hf δ) hn


open Universal
open scoped Kronecker

/-- The fidelity in the coding theorem is the return probability of a
purification when only its source register goes through the channel.
The purifying register and the amplitudes `V` are arbitrary. -/
theorem purification {Φ : Choi.Map D D} (hΦ : IsChannel Φ) (V : Matrix D K ℂ) :
    let v := fun i : K × D => V i.2 i.1
    fidelity (V * Vᴴ) Φ =
      (star v ⬝ᵥ (amplify Φ (ketbra v v) *ᵥ v)).re := by
  let v := fun i : K × D => V i.2 i.1
  have h (A : Matrix D D ℂ) :
      star v ⬝ᵥ (((1 : Matrix K K ℂ) ⊗ₖ A) *ᵥ v) = (V * Vᴴ * A).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm V,Matrix.mul_assoc]
    simp [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,kroneckerMap_apply,
      one_apply,Matrix.trace,Matrix.mul_apply,v]
  obtain ⟨A,_,ha⟩ := hΦ.kraus
  have hA : Φ = operation A := LinearMap.ext ha
  dsimp only
  rw [hA,kraus_fidelity (Matrix.isHermitian_mul_conjTranspose_self _),amplified,evolve,
    Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let B := (1 : Matrix K K ℂ) ⊗ₖ A i
  have hb : B * ketbra v v * Bᴴ = ketbra (B *ᵥ v) (B *ᵥ v) := by
    rw [ketbra,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,ketbra,Matrix.star_mulVec]
  change _ = (star v ⬝ᵥ ((B * ketbra v v * Bᴴ) *ᵥ v)).re
  rw [hb,ketbra_mulVec,dotProduct_smul,smul_eq_mul,Matrix.star_dotProduct (B *ᵥ v),
    mul_comm,h,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]


end
end FromAxioms.Schumacher
