import FromAxioms.Thermal

/-!
# Canonical response and the unique quantum free-energy minimum

The index labels an energy eigenbasis, counting multiplicities. A trial
density matrix may have arbitrary coherences in that basis.
-/
namespace FromAxioms.CanonicalEnergy
noncomputable section
open Real Matrix Shannon Thermal
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [Nonempty I] (E : I → ℝ)

def Z (β : ℝ) := ∑ i, exp (β * -E i)
def numerator (β : ℝ) := ∑ i, exp (β * -E i) * E i
def second (β : ℝ) := ∑ i, exp (β * -E i) * E i ^ 2
def energy (β : ℝ) := numerator E β / Z E β
def variance (β : ℝ) := second E β / Z E β - energy E β ^ 2

theorem positive (β : ℝ) : 0 < Z E β :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

omit [Fintype I] [Nonempty I] in
theorem boltzmann (β : ℝ) (i : I) :
    HasDerivAt (fun b => exp (b * -E i)) (exp (β * -E i) * -E i) β := by
  simpa using ((hasDerivAt_id' β).mul_const (-E i)).exp

omit [Nonempty I] in
theorem dZ (β : ℝ) : HasDerivAt (Z E) (-numerator E β) β := by
  unfold Z numerator
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  simpa only [mul_neg] using boltzmann E β i

theorem first (β : ℝ) : HasDerivAt (fun b => log (Z E b)) (-energy E β) β := by
  rw [energy, ← neg_div]
  exact (dZ E β).log (positive E β).ne'

theorem change (β : ℝ) : HasDerivAt (energy E) (-variance E β) β := by
  have hn : HasDerivAt (numerator E) (-second E β) β := by
    unfold numerator second
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [mul_neg,neg_mul,mul_assoc,sq] using (boltzmann E β i).mul_const (E i)
  have hz := (positive E β).ne'
  refine (hn.div (dZ E β) hz).congr_deriv ?_
  unfold variance energy
  field_simp
  ring

theorem fluctuations (β : ℝ) :
    deriv (fun b => log (Z E b)) β = -energy E β ∧
    deriv (deriv fun b => log (Z E b)) β = variance E β := by
  refine ⟨(first E β).deriv,?_⟩
  rw [show deriv (fun b => log (Z E b)) = fun b => -energy E b from
    funext fun b => (first E b).deriv]
  simpa using (change E β).neg.deriv

theorem heat_capacity {k T : ℝ} (hk : 0 < k) (ht : 0 < T) :
    let β := 1 / (k*T)
    HasDerivAt (fun t => energy E (1 / (k*t))) (k*β^2*variance E β) T := by
  intro β
  have dt : HasDerivAt (fun t => 1 / (k*t)) (-(k*β^2)) T := by
    refine ((hasDerivAt_const T (1:ℝ)).div ((hasDerivAt_id' T).const_mul k)
      (by change k*T ≠ 0; positivity)).congr_deriv ?_
    dsimp [β]
    field_simp
    ring
  refine ((change E β).comp T dt).congr_deriv ?_
  ring

omit [Nonempty I] in
theorem canonical (k T : ℝ) : energy E (1/(k*T)) = meanEnergy E (gibbs E k T) := by
  simp only [energy,numerator,Z,one_div,← div_eq_inv_mul,gibbs,partition,meanEnergy,
    Finset.sum_div,div_mul_eq_mul_div]

variable [DecidableEq I]

def free (k T : ℝ) (ρ : Matrix I I ℂ) :=
  meanEnergy E (fun i => (ρ i i).re) - T * vonNeumann k ρ

theorem unique_minimum {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (tr : ρ.trace = 1) :
    let τ := density E k T
    free E k T τ ≤ free E k T ρ ∧ (free E k T ρ = free E k T τ ↔ ρ = τ) := by
  intro τ
  let p := fun i => (ρ i i).re
  have hp : ∀ i, 0 ≤ p i := fun i => (RCLike.nonneg_iff.mp (hρ.diag_nonneg (i := i))).1
  have sp : ∑ i, p i = 1 := by
    change ∑ i, (ρ i i).re = 1
    rw [← Complex.re_sum, show ∑ i, ρ i i = 1 from tr, Complex.one_re]
  have htau : free E k T τ = meanEnergy E (gibbs E k T) - T * shannon k (gibbs E k T) := by
    have eq := (vonNeumann_eq_diag_iff k hk (density_state E k T).1).mpr
      (by simp only [density,diagonal_apply_eq])
    unfold free τ
    rw [eq]
    simp [density]
  have hd : vonNeumann k ρ ≤ shannon k p := vonNeumann_le_diag k hk hρ
  obtain ⟨hne,hiff⟩ := gibbs_energy_bound E p hk ht hp sp
  have hi := mul_le_mul_of_nonneg_left hd ht.le
  have he : free E k T ρ = meanEnergy E p - T * vonNeumann k ρ := rfl
  refine ⟨by linarith only [htau,he,hi,hne],⟨fun eq => ?_,fun eq => by rw [eq]⟩⟩
  have ep := hiff.mp (by linarith only [htau,he,hi,hne,eq])
  have diag : vonNeumann k ρ = shannon k p := by
    apply mul_left_cancel₀ ht.ne'
    linarith only [htau,he,hi,hne,eq]
  rw [(vonNeumann_eq_diag_iff k hk hρ).mp diag]
  unfold τ density
  rw [← ep]
  congr 1
  funext i
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := i))).2.symm

end
end FromAxioms.CanonicalEnergy
