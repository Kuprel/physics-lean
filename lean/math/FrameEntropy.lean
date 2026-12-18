import math.FrameChannels

/-!
# Entropy as the least randomness of any complete frame

Apply a frame to the second factor of a purification. The output
probabilities appear on the diagonal of the other reduction. Its
entropy is unchanged, so the diagonal entropy bound applies even
when the frame is redundant or has repeated outcomes.
-/
namespace Theory.FrameTheory
noncomputable section
open Matrix StateAutomorphisms Shannon Entanglement Composite Universal
open scoped ComplexOrder MatrixOrder Kronecker
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

def entropy (p : ListSpace ι) := vonNeumann 1 (decode _ p)

def columns (v : κ → Outcome ι) : Matrix ι κ ℂ := Matrix.of fun i j => (v j).val i

omit [DecidableEq κ] in
theorem complete_iff (v : κ → Outcome ι) :
    ∑ j, panel (v j) = 1 ↔ columns v * (columns v)ᴴ = 1 := by
  have e : ∑ j, panel (v j) = columns v * (columns v)ᴴ := by
    ext i k
    simp only [panel,ketbra_apply,Matrix.sum_apply,Matrix.mul_apply,
      conjTranspose_apply,columns,Matrix.of_apply]
  rw [e]

omit [DecidableEq κ] [Fintype κ] in
theorem reading_column {p : ListSpace ι} (hp : Law p) (v : κ → Outcome ι) (i : κ) :
    p (v i) = (((columns v)ᴴ * decode _ p * columns v) i i).re := by
  have e := congrFun (law_coordinates hp).2 (v i)
  rw [quadratic] at e
  refine e.symm.trans ?_
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

omit [DecidableEq κ] in
/-- The Gram matrix on the outcome indices is a transposed reduction. -/
theorem purification_frame {p : ListSpace ι} (hp : Law p)
    (v : κ → Outcome ι) (hv : ∑ j, panel (v j) = 1) :
    ∃ ψ : ι × κ → ℂ, ptraceB (ketbra ψ ψ) = decode _ p ∧
      ptraceA (ketbra ψ ψ) = ((columns v)ᴴ * decode _ p * columns v)ᵀ := by
  let S := CFC.sqrt (decode _ p)
  let W := S * columns v
  let ψ : ι × κ → ℂ := fun x => W x.1 x.2
  have hs : Sᴴ = S := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have sq : S * S = decode _ p := CFC.sqrt_mul_sqrt_self _ (law_coordinates hp).1.1.nonneg
  have l : ptraceB (ketbra ψ ψ) = W * Wᴴ := by
    ext i j; simp [ψ,Matrix.mul_apply,ptraceB_apply,ketbra_apply]
  have r : ptraceA (ketbra ψ ψ) = (Wᴴ * W)ᵀ := by
    ext i j; simp [ψ,Matrix.mul_apply,ptraceA_apply,ketbra_apply,mul_comm]
  refine ⟨ψ,?_,?_⟩
  · rw [l]; unfold W
    rw [conjTranspose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc (columns v),
      (complete_iff v).mp hv,Matrix.one_mul,sq]
  · rw [r]; unfold W
    rw [conjTranspose_mul,hs,← Matrix.mul_assoc,Matrix.mul_assoc _ S S,sq]

/-- All finite frames, including overcomplete ones. Equality can be
recognized by the vanishing of every off-diagonal weighted overlap. -/
theorem entropy_bound {p : ListSpace ι} (hp : Law p)
    (v : κ → Outcome ι) (hv : ∑ j, panel (v j) = 1) :
    entropy p ≤ shannon 1 (p ∘ v) ∧
    (entropy p = shannon 1 (p ∘ v) ↔
      ∀ i j, i ≠ j → ((columns v)ᴴ * decode _ p * columns v) i j = 0) := by
  obtain ⟨ψ,l,r⟩ := purification_frame hp v hv
  have pos := ptraceA_posSemidef (ketbra_posSemidef ψ)
  have diag : p ∘ v = fun i => (ptraceA (ketbra ψ ψ) i i).re := by
    funext i; rw [r]; exact reading_column hp v i
  have eq : entropy p = vonNeumann 1 (ptraceA (ketbra ψ ψ)) := by
    rw [← pure_reduced_entropy,l]; rfl
  rw [eq,diag,vonNeumann_eq_diag_iff 1 zero_lt_one pos]
  refine ⟨vonNeumann_le_diag 1 zero_lt_one pos,?_⟩
  constructor
  · intro he i j hij
    have ee := congrArg (fun A => A j i) he
    rw [r] at ee
    exact ee.trans (diagonal_apply_ne _ (Ne.symm hij))
  · intro he
    ext i j
    by_cases hij : i = j
    · subst j; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij,r,transpose_apply,he j i (Ne.symm hij)]

/-- An eigenbasis attains the bound. -/
theorem entropy_minimum {p : ListSpace ι} (hp : Law p) :
    ∃ v : ι → Outcome ι, ∑ j, panel (v j) = 1 ∧ entropy p = shannon 1 (p ∘ v) := by
  have hh := (law_coordinates hp).1.1.isHermitian
  let U : Matrix ι ι ℂ := hh.eigenvectorUnitary
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have unit (j : ι) : star (fun i => U i j) ⬝ᵥ (fun i => U i j) = 1 := by
    simpa [Matrix.mul_apply,dotProduct] using congrArg (fun A => A j j) u
  let v : ι → Outcome ι := fun j =>
    ⟨fun i => U i j,(ketbra_mem (unit j)).1,complement_pure (unit j)⟩
  have hv : ∑ j, panel (v j) = 1 := (complete_iff _).mpr
    (Unitary.coe_mul_star_self hh.eigenvectorUnitary)
  refine ⟨v,hv,(entropy_bound hp v hv).2.mpr ?_⟩
  have eig : decode _ p = U * diagonal (RCLike.ofReal ∘ hh.eigenvalues) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose] using hh.spectral_theorem
  intro i j hij
  change (Uᴴ * decode _ p * U) i j = 0
  rw [eig,← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.one_mul,Matrix.mul_assoc,u,
    Matrix.mul_one,diagonal_apply_ne _ hij]

theorem entropy_invariant {f : ListSpace ι → ListSpace ι} (h : Reversible f)
    {p} (hp : Law p) : entropy (f p) = entropy p := by
  obtain ⟨U,hu,a⟩ := (reversible_iff _).mp h
  obtain ⟨X,⟨hx,rfl⟩,_⟩ := (frame_iff p).mp hp
  rw [entropy,entropy,a _ hx,decode_table hx.1.isHermitian,
    decode_table (UnitaryActions.conj_mem hu hx).1.isHermitian]
  exact vonNeumann_unitary 1 hx.1 ⟨U,Matrix.mem_unitaryGroup_iff'.mpr hu⟩

theorem divergence_spec {p q : ListSpace ι} (hp : Law p) (hq : Law q) :
    0 ≤ divergence p q ∧ (divergence p q = 0 ↔ p = q) := by
  obtain ⟨⟨hx,tx⟩,ep⟩ := law_coordinates hp
  obtain ⟨⟨hy,ty⟩,eq⟩ := law_coordinates hq
  refine ⟨RelativeEntropy.nonneg hx hy tx ty,?_⟩
  rw [divergence,RelativeEntropy.eq_zero_iff hx hy tx ty]
  exact ⟨fun e => ep.symm.trans ((congrArg (table _) e).trans eq),fun e => congrArg _ e⟩

variable {p : ListSpace (ι × κ)}

theorem decode_left (h : Law p) : decode _ (left p) = ptraceB (decode _ p) :=
  decode_table (ptraceB_posSemidef (law_coordinates h).1.1).isHermitian

theorem decode_right (h : Law p) : decode _ (right p) = ptraceA (decode _ p) :=
  decode_table (ptraceA_posSemidef (law_coordinates h).1.1).isHermitian

/-- Both triangle bounds, with an exact independence criterion. -/
theorem joint_entropy (h : Law p) :
    |entropy (left p) - entropy (right p)| ≤ entropy p ∧
      entropy p ≤ entropy (left p) + entropy (right p) ∧
      (entropy p = entropy (left p) + entropy (right p) ↔ p = independent (left p) (right p)) := by
  obtain ⟨⟨hx,ht⟩,e⟩ := law_coordinates h
  simp only [entropy,independent,decode_left h,decode_right h]
  rw [vonNeumann_subadd_eq_iff 1 zero_lt_one hx ht]
  refine ⟨araki_lieb _ zero_lt_one hx ht,vonNeumann_subadd _ zero_lt_one hx ht,?_⟩
  constructor
  · exact fun eq => e.symm.trans (congrArg (table _) eq)
  intro eq
  have a : ptraceB (decode _ p) ∈ densities ι :=
    ⟨ptraceB_posSemidef hx,(ptraceB_trace _).trans ht⟩
  have b : ptraceA (decode _ p) ∈ densities κ :=
    ⟨ptraceA_posSemidef hx,(ptraceA_trace _).trans ht⟩
  exact table_injective hx.isHermitian (density_product a b).1.isHermitian (e.trans eq)

theorem pure_marginal_entropy (h : p ∈ (laws (ι × κ)).extremePoints ℝ) :
    entropy (left p) = entropy (right p) := by
  obtain ⟨v,hv,rfl⟩ := (pure p).mp h
  simp only [entropy,decode_left h.1,decode_right h.1,decode_table (ketbra_mem hv).1.isHermitian]
  exact pure_reduced_entropy 1 v

/-- Strong subadditivity in the list coordinates. -/
theorem strong_subadditivity {q : ListSpace (ι × κ × α)} (h : Law q) :
    let ab := table _ (StrongSubadditivity.discardC (decode _ q))
    entropy q + entropy (left (right q)) ≤ entropy ab + entropy (right q) := by
  have hx := (law_coordinates h).1.1
  have hd : (StrongSubadditivity.discardC (decode _ q)).PosSemidef :=
    ptraceB_posSemidef (hx.submatrix _)
  dsimp only [entropy]
  rw [decode_left (marginal_laws h).2,decode_right h,decode_table hd.isHermitian]
  exact StrongSubadditivity.strong_subadditivity _ zero_le_one hx

end
end Theory.FrameTheory
