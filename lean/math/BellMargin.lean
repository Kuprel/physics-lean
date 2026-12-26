import math.BellActivation

/-!
# A uniform exponential margin for U9

Whitening the partial transpose averages local conjugations independently
at each site. On Schmidt rank at most two every branch is nonnegative for
an undistillable input. Keeping only the fully randomized branches gives
a quantitative lower bound simultaneously for all tensor powers.
-/

namespace Theory.BellSigns
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder BigOperators
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def TwoTerms (z : I × J → ℂ) : Prop :=
  ∃ a a' : I → ℂ, ∃ b b' : J → ℂ, ∀ i j, z (i,j) = a i * b j + a' i * b' j

theorem TwoTerms.pull {z : I × J → ℂ} (h : TwoTerms z) (V : Mat I) (W : Mat J) :
    TwoTerms ((V ⊗ₖ W)ᴴ *ᵥ z) := by
  obtain ⟨a,c,b,d,e⟩ := h
  refine ⟨Vᴴ *ᵥ a,Vᴴ *ᵥ c,Wᴴ *ᵥ b,Wᴴ *ᵥ d,?_⟩
  intro i j
  rw [conjTranspose_kronecker]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,e,
    mul_add,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> rw [sum_comm] <;> refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def quad (z : I → ℂ) (M : Mat I) : ℝ := (star z ⬝ᵥ (M *ᵥ z)).re

theorem quad_sum {D : Type} [Fintype D] (z : I → ℂ) (v : D → ℝ) (M : D → Mat I) :
    quad z (∑ d, v d • M d) = ∑ d, v d * quad z (M d) := by
  simp only [quad,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,
    Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul]

theorem quad_compress (z : I × J → ℂ) (M : Mat (I × J)) (V : Mat I) (W : Mat J) :
    quad z (compress M V W) = quad ((V ⊗ₖ W)ᴴ *ᵥ z) M := by
  simp only [quad,compress,← mulVec_mulVec,star_mulVec,conjTranspose_conjTranspose]
  rw [dotProduct_mulVec]

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem pile_compare {D : Type} [Fintype D] (R : Mat (I × J)) (V : D → Mat I)
    (W : D → Mat J) (v w : D → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, v i ≤ w i)
    (k : ℕ) (h : ∀ z, TwoTerms z → 0 ≤ quad z (pile k R))
    (z : (Fin k → I) × (Fin k → J) → ℂ) (hz : TwoTerms z) :
    quad z (pile k (∑ i, v i • compress R (V i) (W i))) ≤
    quad z (pile k (∑ i, w i • compress R (V i) (W i))) := by
  rw [pile_random_frame,pile_random_frame,quad_sum,quad_sum]
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => hv _) (fun _ _ => hw _)) ?_
  rw [quad_compress]
  exact h _ (hz.pull _ _)

variable [AddGroup I] [AddGroup J]

private def leftOp (r : Option (Randomization I J)) : Mat I := r.elim 1 first
private def rightOp (r : Option (Randomization I J)) : Mat J := r.elim 1 second
private def prob (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (a s : ℝ)
    (r : Option (Randomization I J)) : ℝ :=
  r.elim a (fun _ => s * (Fintype.card (Randomization I J) : ℝ)⁻¹)

private theorem average_eq {R : Mat (I × J)} (ht : R.trace = 1) (a s : ℝ) :
    (∑ i : Option (Randomization I J), prob I J a s i • compress R (leftOp i) (rightOp i)) =
    a • R + s • ((Fintype.card (I × J) : ℝ)⁻¹ • (1 : Mat (I × J))) := by
  rw [← twirl ht,Fintype.sum_option]
  have h1 : compress R (1 : Mat I) (1 : Mat J) = R := by simp [compress]
  simp only [prob,leftOp,rightOp,Option.elim_none,Option.elim_some,h1,← smul_sum,Finset.expect]
  ext i j
  simp [Complex.real_smul,NNRat.smul_def]
  ring

theorem whiten_lower {R : Mat (I × J)} (ht : R.trace = 1) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) (k : ℕ) (h : ∀ z, TwoTerms z → 0 ≤ quad z (pile k R))
    (z : (Fin k → I) × (Fin k → J) → ℂ) (hz : TwoTerms z) :
    (s * (Fintype.card (I × J) : ℝ)⁻¹)^k * (star z ⬝ᵥ z).re ≤
      quad z (pile k (whiten R s)) := by
  have hl : ∀ i, 0 ≤ prob I J 0 s i := by
    rintro (_|i)
    · exact le_rfl
    · simp only [prob,Option.elim_some]
      positivity
  have hu : ∀ i, prob I J 0 s i ≤ prob I J (1-s) s i := by
    rintro (_|i)
    · exact sub_nonneg.mpr hs'.le
    · exact le_rfl
  have e := pile_compare R leftOp rightOp _ _ hl hu k h z hz
  rw [average_eq ht,average_eq ht,zero_smul,zero_add,smul_smul,pile_scale,pile_one] at e
  simpa only [quad,Matrix.smul_mulVec,one_mulVec,dotProduct_smul,Complex.real_smul,
    Complex.re_ofReal_mul,whiten,smul_smul] using e

section
variable {m n : ℕ}

/-- The same positive base works for every block size. -/
def Margin (ρ : Mat (Fin m × Fin n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → ∀ z : Copies m n k → ℂ, TwoTerms z →
    c^k * (star z ⬝ᵥ z).re ≤ quad z (partialB (copies ρ k))

theorem partialB_whiten (ρ : Mat (Fin m × Fin n)) (s : ℝ) :
    partialB (whiten ρ s) = whiten (partialB ρ) s := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [partialB,whiten,Matrix.one_apply,eq_comm (a := d)]

theorem margin_whiten [NeZero m] [NeZero n] {ρ : Mat (Fin m × Fin n)}
    (ht : ρ.trace = 1) (hu : ¬Distillable ρ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Margin (whiten ρ s) := by
  have ht' : (partialB ρ).trace = 1 := ht
  refine ⟨s * (Fintype.card (Fin m × Fin n) : ℝ)⁻¹,by positivity,?_⟩
  intro k hk z hz
  change _ ≤ quad z (pile k (partialB (whiten ρ s)))
  rw [partialB_whiten]
  exact whiten_lower ht' hs hs' k (fun w hw => le_of_not_gt fun hn =>
    hu ⟨k,hk,w,hw,hn⟩) z hz

private theorem dimensions {ρ : Mat (Fin m × Fin n)} (hd : density ρ) :
    NeZero m ∧ NeZero n := by
  have hc : Nonempty (Fin m × Fin n) := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    have : ρ.trace = 0 := by simp [trace]
    exact one_ne_zero (hd.2.symm.trans this)
  obtain ⟨i,j⟩ := hc.some
  exact ⟨⟨(Nat.zero_le i.val |>.trans_lt i.isLt).ne'⟩,
    ⟨(Nat.zero_le j.val |>.trans_lt j.isLt).ne'⟩⟩

theorem counterexample_margin {ρ : Mat (Fin m × Fin n)} (hd : density ρ)
    (he : ¬Locc.Separable ρ) (hn : ¬Conclusion ρ) :
    ∃ S : Mat (Fin m × Fin n), density S ∧ S.PosDef ∧ ¬Locc.Separable S ∧
      Margin S ∧ ¬Conclusion S ∧ ((partialB ρ).PosSemidef → (partialB S).PosDef) := by
  obtain ⟨hm,hn'⟩ := dimensions hd
  obtain ⟨s,hs,hs',hg⟩ := whiten_entangled (fun h => he ((separable_iff_hull hd.2).mpr h))
  obtain ⟨hp,ht⟩ := whiten_density hd.1 hd.2 hs hs'
  refine ⟨whiten ρ s,⟨hp.posSemidef,ht⟩,hp,fun h => hg ((separable_iff_hull ht).mp h),
    margin_whiten hd.2 (fun h => hn (manyCopyNonlocality_of_distillable hd h)) hs hs',?_,?_⟩
  · exact failure_iff.mpr fun k hk => localAt_iff.mpr
      ((localAt_iff.mp (failure_iff.mp hn k hk)).whitened hd.2 hs hs')
  · intro hpt
    rw [partialB_whiten]
    exact (whiten_density hpt hd.2 hs hs').1

theorem manyCopyNonlocality_iff_margin :
    manyCopyNonlocality ↔
      ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ρ.PosDef → ¬Locc.Separable ρ →
        Margin ρ → ¬Gain ρ → Conclusion ρ := by
  constructor
  · exact fun h m n ρ hd _ he _ _ => h m n ρ hd he
  · intro h m n ρ hd he
    by_contra hn
    obtain ⟨S,hs,hp,hu,hm,hno,_⟩ := counterexample_margin hd he hn
    exact hno (h m n S hs hp hu hm (fun g => hno (manyCopyNonlocality_of_gain hs g)))

/-- On the NPT side we need only consider states for which every
intermediate PPT state on the line to white noise is separable. -/
def PPTSplit (ρ : Mat (Fin m × Fin n)) : Prop :=
  (partialB ρ).PosDef ∨ (¬(partialB ρ).PosSemidef ∧
    ∀ s : ℝ, 0 < s → s < 1 → (partialB (whiten ρ s)).PosSemidef →
      Locc.Separable (whiten ρ s))

theorem manyCopyNonlocality_iff_split :
    manyCopyNonlocality ↔
      ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ρ.PosDef → ¬Locc.Separable ρ →
        Margin ρ → ¬Gain ρ → PPTSplit ρ → Conclusion ρ := by
  constructor
  · exact fun h m n ρ hd _ he _ _ _ => h m n ρ hd he
  · intro h
    apply manyCopyNonlocality_iff_margin.mpr
    intro m n ρ hd hp he hm hg
    by_contra hn
    have noPPT (R : Mat (Fin m × Fin n)) (hd' : density R) (hn' : ¬Conclusion R)
        (ht : (partialB R).PosSemidef) : Locc.Separable R := by
      by_contra hu
      obtain ⟨S,hs,hp',he',hm',hno,hpt⟩ := counterexample_margin hd' hu hn'
      exact hno (h m n S hs hp' he' hm' (fun g => hno (manyCopyNonlocality_of_gain hs g))
        (.inl (hpt ht)))
    apply hn
    apply h m n ρ hd hp he hm hg
    refine .inr ⟨fun ht => he (noPPT ρ hd hn ht),?_⟩
    intro s hs hs' ht
    obtain ⟨hm',hn'⟩ := dimensions hd
    obtain ⟨hpd,htr⟩ := whiten_density hd.1 hd.2 hs hs'
    exact noPPT _ ⟨hpd.posSemidef,htr⟩ (failure_iff.mpr fun k hk => localAt_iff.mpr
      ((localAt_iff.mp (failure_iff.mp hn k hk)).whitened hd.2 hs hs')) ht

end
end
end Theory.BellSigns
