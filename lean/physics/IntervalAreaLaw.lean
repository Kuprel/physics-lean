import physics.BufferDiscount

/-!
# A uniform entropy bound for a gapped spin chain

The local dimensions can differ from site to site, up to a common bound `q`. A term is
indexed by its support, which lies in `R + 1` consecutive sites. Only the gap of the whole
Hamiltonian enters. The bound does not depend on the length of the chain or the interval.

Adapted from QICLean, Apache License 2.0. See `licenses/NOTICE` for the source files and the changes.
-/

section

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace Theory.Sites

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ground space of `H` at the energy `E₀`: the eigenspace of `H` at `E₀`, as a subspace of
the Euclidean space. Area law, `00-introduction.tex`, lines 44–47. -/
noncomputable def groundSpace (H : Matrix n n ℂ) (E₀ : ℝ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  Module.End.eigenspace (toEuclideanLin H) (E₀ : ℂ)

theorem mem_groundSpace_iff {H : Matrix n n ℂ} {E₀ : ℝ} {ψ : EuclideanSpace ℂ n} :
    ψ ∈ groundSpace H E₀ ↔ toEuclideanLin H ψ = (E₀ : ℂ) • ψ :=
  Module.End.mem_eigenspace_iff

/-- `H` is gapped at `E₀` with gap `Δ`: its ground space at `E₀` is nonzero, and every other
eigenvalue is real and at least `E₀ + Δ`. For `0 < Δ` this makes `E₀` the ground energy and
`Δ` a lower bound on the gap. Area law, `00-introduction.tex`, lines 44–47; polynomial-PEPS,
`eq:global-gap`. -/
def IsGapped (H : Matrix n n ℂ) (E₀ Δ : ℝ) : Prop :=
  groundSpace H E₀ ≠ ⊥ ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin H) μ → μ = E₀ ∨ ((E₀ + Δ : ℝ) : ℂ) ≤ μ

/-- The action of the gap defect `H - E₀ I - Δ (I - |Ω⟩⟨Ω|)` on a vector. -/
private theorem toEuclideanLin_gap_apply (H : Matrix n n ℂ) (E₀ Δ : ℝ)
    (Ω ψ : EuclideanSpace ℂ n) :
    toEuclideanLin (H - (E₀ : ℂ) • 1 -
        (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) ψ =
      toEuclideanLin H ψ - (E₀ : ℂ) • ψ - (Δ : ℂ) • (ψ - ⟪Ω, ψ⟫_ℂ • Ω) := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
    LinearMap.id_apply, toEuclideanLin_vecMulVec_star_self_apply]

/-- **The operator gap inequality.** If `H` is Hermitian and gapped at `E₀` with gap `Δ`, and
its ground space is the line through the unit vector `Ω`, then
`H - E₀ I ≥ Δ (I - |Ω⟩⟨Ω|)`. No sign of `Δ` is needed. Area law, `00-introduction.tex`,
lines 44–47 (`thm:area`); polynomial-PEPS, `eq:global-gap`. -/
theorem IsGapped.posSemidef_sub_smul_one {H : Matrix n n ℂ} {E₀ Δ : ℝ}
    {Ω : EuclideanSpace ℂ n} (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped H E₀ Δ)
    (hspan : groundSpace H E₀ = Submodule.span ℂ {Ω}) :
    (H - (E₀ : ℂ) • (1 : Matrix n n ℂ) - (Δ : ℂ) •
      (1 - vecMulVec (fun x ↦ Ω x) (star (fun x ↦ Ω x)))).PosSemidef := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  have hlin : toEuclideanLin H Ω = (E₀ : ℂ) • Ω :=
    mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω)
  rw [← isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr (hH.gap E₀ Δ Ω), fun ψ ↦ ?_⟩
  set G := toEuclideanLin (H - (E₀ : ℂ) • 1 -
    (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))))
  have hG : G.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hH.gap E₀ Δ Ω)
  let b := hH.eigenvectorBasis
  have hTb (k : n) : toEuclideanLin H (b k) = ((hH.eigenvalues k : ℝ) : ℂ) • b k := by
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul]
    exact (hH.mulVec_eigenvectorBasis k).trans (RCLike.real_smul_eq_coe_smul _ _)
  -- Every eigenvector of `H` is an eigenvector of the gap defect, with eigenvalue `≥ 0`.
  have hGb (k : n) : ∃ ν : ℝ, 0 ≤ ν ∧ G (b k) = (ν : ℂ) • b k := by
    by_cases hk : hH.eigenvalues k = E₀
    · have hmem : b k ∈ groundSpace H E₀ := mem_groundSpace_iff.mpr (by rw [hTb, hk])
      rw [hspan] at hmem
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      have hinner : ⟪Ω, b k⟫_ℂ = a := by
        rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
        simp
      refine ⟨0, le_rfl, ?_⟩
      rw [toEuclideanLin_gap_apply, hTb, hk, hinner, ha]
      simp
    · have hne : b k ≠ 0 := b.orthonormal.ne_zero k
      have hev : Module.End.HasEigenvalue (toEuclideanLin H) (hH.eigenvalues k : ℂ) :=
        Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (hTb k), hne⟩
      have hge : E₀ + Δ ≤ hH.eigenvalues k := by
        rcases hgap.2 _ hev with h | h
        · exact absurd (Complex.ofReal_inj.mp h) hk
        · exact Complex.real_le_real.mp h
      have horth : ⟪Ω, b k⟫_ℂ = 0 := by
        have h := hT Ω (b k)
        rw [hlin, hTb, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
        have h' : ((hH.eigenvalues k : ℂ) - E₀) * ⟪Ω, b k⟫_ℂ = 0 := by
          linear_combination -h
        exact (mul_eq_zero.mp h').resolve_left
          (sub_ne_zero.mpr (fun h ↦ hk (Complex.ofReal_inj.mp h)))
      refine ⟨hH.eigenvalues k - E₀ - Δ, by linarith, ?_⟩
      rw [toEuclideanLin_gap_apply, hTb, horth, zero_smul, sub_zero]
      push_cast
      module
  choose ν hν hGν using hGb
  rw [← b.sum_inner_mul_inner (G ψ) ψ, map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [hG ψ (b k), hGν k, inner_smul_right, mul_assoc, RCLike.re_to_complex,
    Complex.re_ofReal_mul]
  exact mul_nonneg (hν k) (by rw [← RCLike.re_to_complex, inner_mul_symm_re_eq_norm]; positivity)

end Theory.Sites

end

section

namespace Theory.SpinInterval
noncomputable section

theorem weights {V Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    ∃ (m : ℕ) (w : ℝ), 0 < w ∧ w ≤ 1/2 ∧ m*w = 2 ∧
      m*(4*w^2*V) ≤ Δ/2 ∧ w/(1-w) ≤ r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 4 (max (32*V/Δ) (4/r)))
  have h4 : (4:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hv := (div_lt_iff₀ hΔ).mp
    ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hm))
  have hs := (div_lt_iff₀ hr).mp
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hm))
  have h : (0:ℝ) < m := by linarith
  have he : (2:ℝ)/m ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨m,2/m,by positivity,he,mul_div_cancel₀ _ h.ne',?_,?_⟩
  · rw [show (m:ℝ)*(4*(2/m)^2*V) = 16*V/m by field_simp; ring]
    exact (div_le_iff₀ h).mpr (by linarith)
  rw [div_le_iff₀ (show (0:ℝ) < 1-2/m by linarith)]
  exact ((div_le_iff₀ h).mpr (show 2 ≤ r/2*m by linarith)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left he hr.le])
end
end Theory.SpinInterval

end

section

namespace Theory.SpinInterval
open Theory.Sites Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {L R q : ℕ} {n : Fin L → ℕ} {J : ℝ}

abbrev sites (X : ChainSupport L R) := X.val

def size (q R : ℕ) := (q:ℝ)^(R+1)
def budget (q R : ℕ) := 1 + (chainCrossConst R : ℝ) * Real.log (Real.exp 1 * size q R)^2
def cost (q R : ℕ) (J : ℝ) := (chainCrossConst R : ℝ) * (size q R ^ 2 * J)

theorem support_dim (hq : 1 ≤ q) (h : ∀ i, n i ≤ q) (X : ChainSupport L R) :
    (Theory.Buffer.supportDim n X.val : ℝ) ≤ size q R := by
  have u : Theory.Buffer.supportDim n X.val ≤ q^(R+1) := by
    unfold Theory.Buffer.supportDim
    calc
      _ ≤ ∏ _i ∈ X.val, q := Finset.prod_le_prod (fun i _ => h i)
      _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hq X.property.card_le
  unfold size
  exact_mod_cast u

theorem log_budget (hq : 1 ≤ q) (h : ∀ i, n i ≤ q) (a b : ℕ) :
    cutLogBudget (sites (L:=L) (R:=R)) n (interval L a b) ≤ budget q R := by
  refine (cutLogBudget_le (d:=size q R) (fun X _ => support_dim hq h X)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_crossingTerms_interval_le a b)) (sq_nonneg _))

theorem energy_budget (hq : 1 ≤ q) (h : ∀ i, n i ≤ q) (hJ : 0 ≤ J) (a b : ℕ) :
    (∑ X ∈ crossingTerms (sites (L:=L) (R:=R)) (interval L a b),
      (Theory.Buffer.supportDim n X.val : ℝ)^2 * J) ≤ cost q R J := by
  have hle (X : ChainSupport L R) :
      (Theory.Buffer.supportDim n X.val : ℝ)^2 * J ≤ size q R ^ 2 * J :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (support_dim hq h X) 2) hJ
  refine (Finset.sum_le_card_nsmul _ _ _ (fun X _ => hle X)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_crossingTerms_interval_le a b))
    (mul_nonneg (sq_nonneg _) hJ)

theorem sites_entropy (hp : ∀ i, 1 ≤ n i) (h : ∀ i, n i ≤ q)
    {ψ : EuclideanSpace ℂ (∀ i, Fin (n i))} (hψ : ‖ψ‖ = 1) (B : Finset (Fin L)) :
    regionEntropy ψ B ≤ B.card * Real.log q := by
  let : ∀ i, NeZero (n i) := fun i => ⟨Nat.ne_of_gt (hp i)⟩
  refine (regionEntropy_le_log_card (fun i => Fin (n i)) hψ B).trans ?_
  have dim : Fintype.card (RegionConfig (fun i => Fin (n i)) B) ≤ q^B.card := by
    simp only [RegionConfig,Fintype.card_pi,Fintype.card_fin]
    refine (Finset.prod_le_prod (g:=fun _ => q)
      (fun i _ => h i.val)).trans ?_
    simp
  have hpos : 0 < (Fintype.card (RegionConfig (fun i => Fin (n i)) B) : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  rw [← Real.log_pow]
  exact Real.log_le_log hpos (by exact_mod_cast dim)

/-- The jth outer interval has a margin of jR sites at either end.
Truncation at the ends of the finite chain is implicit in interval. -/
def margin (L R a b j : ℕ) := interval L (a-j*R) (b+j*R) \ interval L a b

theorem nested (L R a b : ℕ) : Monotone (margin L R a b) := by
  intro j k hj
  have h := Nat.mul_le_mul_right R hj
  exact Finset.sdiff_subset_sdiff (interval_mono (by omega) (by omega)) le_rfl

theorem outer (L R a b j : ℕ) :
    interval L a b ∪ margin L R a b j = interval L (a-j*R) (b+j*R) :=
  Finset.union_sdiff_of_subset (interval_mono (by omega) (by omega))

theorem unique_shell (a b : ℕ) (X : ChainSupport L R) {j k : ℕ}
    (hj : (∃ v ∈ X.val, v ∈ interval L a b ∪ margin L R a b (j+1)) ∧
      ∃ v ∈ X.val, v ∉ interval L a b ∪ margin L R a b (j+1))
    (hk : (∃ v ∈ X.val, v ∈ interval L a b ∪ margin L R a b (k+1)) ∧
      ∃ v ∈ X.val, v ∉ interval L a b ∪ margin L R a b (k+1)) : j = k := by
  rw [outer] at hj hk
  exact le_antisymm (le_of_not_gt fun h => not_splits_two_shells X.property h hk hj)
    (le_of_not_gt fun h => not_splits_two_shells X.property h hj hk)
end
end Theory.SpinInterval

end

section

namespace Theory.SpinInterval
open Theory.Sites Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {q R L : ℕ} {J Δ : ℝ}

theorem allowed (hJ : 0 ≤ J) (hΔ : 0 < Δ) {b B : ℝ} (h : 1 ≤ b) (hle : b ≤ B) :
    Theory.Buffer.tailRadius (J/Δ) B ≤ Theory.Buffer.tailRadius (J/Δ) b := by
  have hθ := div_nonneg hJ hΔ.le
  have hb : 0 < b := by linarith
  unfold Theory.Buffer.tailRadius
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (by positivity))) (by norm_num))

def bound (q R m : ℕ) (J Δ w : ℝ) :=
  4*((2*(m*R) : ℕ) : ℝ)*Real.log q +
  m*(1024*Real.exp 1*(J/Δ)*budget q R*w^2) - m*Real.log (1-(Δ/2)/Δ)

theorem interval_bound (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    {m : ℕ} {w : ℝ} (hw : 0 < w) (half : w ≤ 1/2) (mass : m*w = 2)
    (energy : m*(4*w^2*cost q R J) ≤ Δ/2)
    (radius : w/(1-w) ≤ Theory.Buffer.tailRadius (J/Δ) (budget q R))
    {n : Fin L → ℕ} (hpos : ∀ i, 1 ≤ n i) (hdim : ∀ i, n i ≤ q)
    (h : ChainSupport L R → Matrix (∀ i, Fin (n i)) (∀ i, Fin (n i)) ℂ)
    (locality : ∀ X, IsSupportedOn (h X) X.val)
    (herm : ∀ X, (h X).IsHermitian) (strength : ∀ X, ‖h X‖ ≤ J)
    {e : ℝ} {ψ : EuclideanSpace ℂ (∀ i, Fin (n i))}
    (unit : ‖ψ‖ = 1) (gap : IsGapped (∑ X, h X) e Δ)
    (unique : groundSpace (∑ X, h X) e = Submodule.span ℂ {ψ}) (a b : ℕ) :
    regionEntropy ψ (interval L a b) ≤ bound q R m J Δ w := by
  classical
  let X := interval L a b
  let T := fun j => margin L R a b (j+1)
  let B := margin L R a b m
  let D := sites (R:=R) (L:=L)
  have hbudget (j : ℕ) : cutLogBudget D n (X ∪ T j) ≤ budget q R := by
    unfold X T
    rw [outer]
    exact log_budget hq hdim _ _
  have hcost (j : ℕ) : (∑ Y ∈ crossingTerms D (X ∪ T j),
      (Theory.Buffer.supportDim n (D Y) : ℝ)^2 * J) ≤ cost q R J := by
    unfold X T
    rw [outer]
    exact energy_budget hq hdim hJ _ _
  have eig : toEuclideanLin (∑ Y, h Y) ψ = (e : ℂ) • ψ := by
    apply mem_groundSpace_iff.mp
    rw [unique]
    exact Submodule.mem_span_singleton_self _
  have hermsum : (∑ Y, h Y).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun Y _ => (herm Y).eq)
  have psd := gap.posSemidef_sub_smul_one hermsum unit unique
  have disj : Disjoint X B := Finset.disjoint_sdiff
  have hm : ∑ _j ∈ Finset.range m, w = 2 := by simpa using mass
  have hc : (∑ j ∈ Finset.range m, 4*w^2 * ∑ Y ∈ crossingTerms D (X ∪ T j),
      (Theory.Buffer.supportDim n (D Y) : ℝ)^2 * J) ≤ Δ/2 := by
    refine le_trans (Finset.sum_le_sum (g:=fun _ => 4*w^2*cost q R J)
      (fun j _ => mul_le_mul_of_nonneg_left (hcost j) (by positivity))) ?_
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using energy
  have he := Theory.Buffer.two_mul_condEntropy_le X T
    (fun _ _ hij => nested L R a b (Nat.succ_le_succ hij))
    (fun _ => Finset.disjoint_sdiff) (fun _ => w) (fun _ => hw) (fun _ => half)
    unit h D locality herm hJ strength (fun Y _ _ => unique_shell a b Y)
    hΔ eig psd (half_lt_self hΔ) hc
    (fun j _ => radius.trans (allowed hJ hΔ (Theory.Buffer.one_le_cutLogBudget _ _) (hbudget j)))
    hm disj (fun _ hj => nested L R a b hj)
  have hsum : (∑ j ∈ Finset.range m, 1024*Real.exp 1*(J/Δ)*cutLogBudget D n (X ∪ T j)*w^2)
      ≤ (m:ℝ)*(1024*Real.exp 1*(J/Δ)*budget q R*w^2) := by
    have hθ := div_nonneg hJ hΔ.le
    have h' : ∀ j ∈ Finset.range m, 1024*Real.exp 1*(J/Δ)*cutLogBudget D n (X ∪ T j)*w^2 ≤
        1024*Real.exp 1*(J/Δ)*budget q R*w^2 := fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbudget j) (by positivity))
        (sq_nonneg _)
    simpa only [nsmul_eq_mul,Finset.card_range] using Finset.sum_le_card_nsmul _ _ _ h'
  have hB := (sites_entropy hpos hdim unit B).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_interval_enlargement_sdiff_le L a b (m*R)))
    (Real.log_nonneg (by exact_mod_cast hq)))
  have hX := regionEntropy_le_union_add (fun i => Fin (n i)) unit disj
  change regionEntropy ψ X ≤ _
  unfold bound
  linarith only [he,hsum,hB,hX]

/-- One constant works simultaneously for every chain, Hamiltonian,
normalized ground vector and interval in the indicated class. -/
theorem area_law (R : ℕ) (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (n : Fin L → ℕ),
      (∀ i, 1 ≤ n i) → (∀ i, n i ≤ q) →
      ∀ h : ChainSupport L R → Matrix (∀ i, Fin (n i)) (∀ i, Fin (n i)) ℂ,
      (∀ X, IsSupportedOn (h X) X.val) →
      (∀ X, (h X).IsHermitian) → (∀ X, ‖h X‖ ≤ J) →
      ∀ (e : ℝ) (ψ : EuclideanSpace ℂ (∀ i, Fin (n i))),
      ‖ψ‖ = 1 → IsGapped (∑ X, h X) e Δ →
      groundSpace (∑ X, h X) e = Submodule.span ℂ {ψ} →
      ∀ a b : ℕ, regionEntropy ψ (interval L a b) ≤ C := by
  have r : 0 < Theory.Buffer.tailRadius (J/Δ) (budget q R) := by
    unfold Theory.Buffer.tailRadius budget
    positivity
  obtain ⟨m,w,hw,half,mass,energy,radius⟩ := weights (V:=cost q R J) hΔ r
  refine ⟨max 0 (bound q R m J Δ w),le_max_left _ _,?_⟩
  intro L n hp hd h loc herm norm e ψ unit gap unique a b
  exact (interval_bound hq hJ hΔ hw half mass energy radius hp hd h loc herm norm unit
    gap unique a b).trans (le_max_right _ _)
end
end Theory.SpinInterval

end
