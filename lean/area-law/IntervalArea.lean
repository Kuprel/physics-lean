import IntervalArea.Chain

/-!
# A uniform entropy bound for a gapped spin chain

Local dimensions n i can differ at every site. A term is indexed by
its nonempty support of diameter at most R. Use zero terms on unused
supports. Only the gap of the full Hamiltonian enters this proof.

The estimate of conditional entropy is QICLean's
`Entropy.two_mul_condEntropy_le`. It implements the nested filter
argument from the area-law manuscript, Lemma 3.2. The use of
constant-width shells for chains follows the strategy of
TNLean.MPS.AreaLaw.Entropy.BufferDiscount. Here we bound all terms
and all buffer Hilbert spaces using a common cap on the site dimensions.
-/
namespace FromAxioms.SpinInterval
open ManyBody Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {q R L : ℕ} {J Δ : ℝ}

theorem allowed (hJ : 0 ≤ J) (hΔ : 0 < Δ) {b B : ℝ} (h : 1 ≤ b) (hle : b ≤ B) :
    Entropy.tailRadius (J/Δ) B ≤ Entropy.tailRadius (J/Δ) b := by
  have hθ := div_nonneg hJ hΔ.le
  have hb : 0 < b := by linarith
  unfold Entropy.tailRadius
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (by positivity))) (by norm_num))

def bound (q R m : ℕ) (J Δ w : ℝ) :=
  4*((2*(m*R) : ℕ) : ℝ)*Real.log q +
  m*(1024*Real.exp 1*(J/Δ)*budget q R*w^2) - m*Real.log (1-(Δ/2)/Δ)

theorem interval_bound (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    {m : ℕ} {w : ℝ} (hw : 0 < w) (half : w ≤ 1/2) (mass : m*w = 2)
    (energy : m*(4*w^2*cost q R J) ≤ Δ/2)
    (radius : w/(1-w) ≤ Entropy.tailRadius (J/Δ) (budget q R))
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
      (Entropy.supportDim n (D Y) : ℝ)^2 * J) ≤ cost q R J := by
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
      (Entropy.supportDim n (D Y) : ℝ)^2 * J) ≤ Δ/2 := by
    refine le_trans (Finset.sum_le_sum (g:=fun _ => 4*w^2*cost q R J)
      (fun j _ => mul_le_mul_of_nonneg_left (hcost j) (by positivity))) ?_
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using energy
  have he := Entropy.two_mul_condEntropy_le X T
    (fun _ _ hij => nested L R a b (Nat.succ_le_succ hij))
    (fun _ => Finset.disjoint_sdiff) (fun _ => w) (fun _ => hw) (fun _ => half)
    unit h D locality herm hJ strength (fun Y _ _ => unique_shell a b Y)
    hΔ eig psd (half_lt_self hΔ) hc
    (fun j _ => radius.trans (allowed hJ hΔ (Entropy.one_le_cutLogBudget _ _) (hbudget j)))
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
  have r : 0 < Entropy.tailRadius (J/Δ) (budget q R) := by
    unfold Entropy.tailRadius budget
    positivity
  obtain ⟨m,w,hw,half,mass,energy,radius⟩ := weights (V:=cost q R J) hΔ r
  refine ⟨max 0 (bound q R m J Δ w),le_max_left _ _,?_⟩
  intro L n hp hd h loc herm norm e ψ unit gap unique a b
  exact (interval_bound hq hJ hΔ hw half mass energy radius hp hd h loc herm norm unit
    gap unique a b).trans (le_max_right _ _)
end
end FromAxioms.SpinInterval

#print axioms FromAxioms.SpinInterval.area_law
