import math.PetzRecovery

/-!
# The Petz equality criterion for finite channels

The support-restricted Petz map can be extended to a channel by sending
the orthogonal complement to a fixed pure state. Data processing in the
reverse direction then gives the converse. The final formulation uses
the trace adjoint, independent of any operator-sum representation.
-/
namespace Theory.Petz
open Matrix QuantumChannels RelativeEntropy
open scoped ComplexOrder
noncomputable section

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
  {ρ σ : Matrix n n ℂ} {K : ι → Matrix m n ℂ}

def fill (a : n) (T : Matrix m m ℂ) (j : m) : Matrix n m ℂ :=
  single a j (1 : ℂ) * (1 - projection T)

theorem fill_sum (a : n) (T : Matrix m m ℂ) :
    ∑ j, (fill a T j)ᴴ * fill a T j = 1 - projection T := by
  have e : (∑ j : m, single j j (1 : ℂ)) = 1 := by
    ext i j
    simp [Matrix.sum_apply,single_apply,ite_and,Matrix.one_apply,eq_comm]
  have f (j) : (fill a T j)ᴴ * fill a T j =
      (1 - projection T) * single j j (1 : ℂ) * (1 - projection T) := by
    rw [fill,conjTranspose_mul,conjTranspose_single,star_one,conjTranspose_sub,
      conjTranspose_one,projection_star,← Matrix.mul_assoc,Matrix.mul_assoc (1-projection T),
      single_mul_single_same,one_mul]
  simp only [f,← Matrix.sum_mul,← Matrix.mul_sum,e,Matrix.mul_one]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,projection_sq,sub_self,
    sub_zero]

def completed (K : ι → Matrix m n ℂ) (σ : Matrix n n ℂ) (a : n) : ι ⊕ m → Matrix n m ℂ :=
  Sum.elim (operators K σ) (fill a (evolve K σ))

theorem completed_sum (K : ι → Matrix m n ℂ) (hq : σ.PosSemidef) (a : n) :
    ∑ i, (completed K σ a i)ᴴ * completed K σ a i = 1 := by
  rw [Fintype.sum_sum_type]
  change (∑ i, (operators K σ i)ᴴ * operators K σ i) +
    (∑ j, (fill a (evolve K σ) j)ᴴ * fill a (evolve K σ) j) = 1
  rw [operators_sum K hq,fill_sum,add_sub_cancel]

theorem left_support (hp : ρ.PosSemidef) (hq : σ.PosSemidef) (hs : Supported ρ σ) :
    (1 - projection σ) * ρ = 0 := by
  have e : projection σ * ρ = ρ := by
    simpa only [conjTranspose_mul,projection_star,hp.isHermitian.eq] using
      congrArg conjTranspose (support_mul hp hq hs)
  rw [Matrix.sub_mul,Matrix.one_mul,e,sub_self]

omit [Fintype n] in
theorem fill_zero (a : n) {T U : Matrix m m ℂ} (ht : T.PosSemidef) (hu : U.PosSemidef)
    (hs : Supported T U) (j : m) : fill a U j * T = 0 := by
  rw [fill,Matrix.mul_assoc,left_support ht hu hs,Matrix.mul_zero]

theorem completed_eq (K : ι → Matrix m n ℂ) (hq : σ.PosSemidef) (a : n)
    {T : Matrix m m ℂ} (ht : T.PosSemidef) (hs : Supported T (evolve K σ)) :
    evolve (completed K σ a) T = recover K σ T := by
  rw [← evolve_operators,evolve,Fintype.sum_sum_type]
  simp only [completed,Sum.elim_inl,Sum.elim_inr,fill_zero a ht (evolve_pos K hq) hs,
    Matrix.zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem kraus_iff (hk : ∑ i, (K i)ᴴ * K i = 1) (hp : ρ.PosSemidef)
    (hq : σ.PosSemidef) (hs : Supported ρ σ) :
    relativeEntropy (evolve K ρ) (evolve K σ) = relativeEntropy ρ σ ↔
    recover K σ (evolve K ρ) = ρ ∧ recover K σ (evolve K σ) = σ := by
  refine ⟨fun h => ⟨recover_of_eq hk hp hq hs h,recover_reference hk hq⟩, ?_⟩
  rintro ⟨hr,hs'⟩
  cases isEmpty_or_nonempty n with
  | inl h =>
    rw [Subsingleton.elim ρ σ,RelativeEntropy.self,RelativeEntropy.self]
  | inr h =>
    obtain ⟨a⟩ := h
    have e := kraus_data_processing (completed_sum K hq a) (evolve_pos K hp) (evolve_pos K hq)
    rw [completed_eq K hq a (evolve_pos K hp) (support_evolve K hs),
      completed_eq K hq a (evolve_pos K hq) (fun _ _ h => h),hr,hs'] at e
    exact le_antisymm (kraus_data_processing hk hp hq) e

variable {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}

/-- Trace adjoint, computed against matrix units. -/
def dual (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (X : Matrix m m ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (Φ (single j i 1) * X).trace

/-- The canonical Petz map for the reference σ. -/
def petzMap (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (σ : Matrix n n ℂ) (T : Matrix m m ℂ) :=
  root σ * dual Φ (inverseRoot (Φ σ) * T * inverseRoot (Φ σ)) * root σ

omit [DecidableEq m] in
theorem dual_eq (e : ∀ X, Φ X = evolve K X) (T : Matrix m m ℂ) : dual Φ T = pull K T := by
  ext i j
  rw [dual,of_apply,e,pairing,trace_single_mul,one_smul]

theorem petzMap_eq (e : ∀ X, Φ X = evolve K X) (σ : Matrix n n ℂ) (T : Matrix m m ℂ) :
    petzMap Φ σ T = recover K σ T := by
  rw [petzMap,dual_eq e,e,recover]

/-- Equality in data processing is equivalent to recovery of both
positive inputs by the Petz map. Normalization is unnecessary. -/
theorem equality_iff (h : IsChannel Φ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef)
    (hf : relativeEntropy ρ σ ≠ ⊤) :
    relativeEntropy (Φ ρ) (Φ σ) = relativeEntropy ρ σ ↔
    petzMap Φ σ (Φ ρ) = ρ ∧ petzMap Φ σ (Φ σ) = σ := by
  obtain ⟨K,hk,e⟩ := h.kraus
  have hs : Supported ρ σ := by_contradiction fun a => hf (top_iff.mpr a)
  rw [petzMap_eq e,petzMap_eq e,e,e,kraus_iff hk hp hq hs]

end
end Theory.Petz
