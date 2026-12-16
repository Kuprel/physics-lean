import FromAxioms.DoubleCommutant

/-!
# The off-diagonal block of the two-vector orbit projection

For vectors a,v, project onto the closure of (A a,A v). The upper
right block Y of this projection commutes with the algebra. If
(u,ψ) is orthogonal to that orbit, the real parts of ⟨u,Yψ⟩ and
⟨a,Yv⟩ have opposite signs. Equality forces u to be orthogonal to
the entire orbit of a. We will use this to find the orthogonal
complement of a relative Tomita graph.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant Submodule Set Complex
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : StarSubalgebra ℂ (H →L[ℂ] H)}

def vec (x y : H) : Pair H := WithLp.toLp 2 (x,y)

def orbit (M : StarSubalgebra ℂ (H →L[ℂ] H)) (a v : H) : Submodule ℂ (Pair H) where
  carrier := {z | ∃ T ∈ M, vec (T a) (T v) = z}
  zero_mem' := ⟨0,M.zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨T,hT,rfl⟩ ⟨S,hS,rfl⟩
    exact ⟨T+S,M.add_mem hT hS,rfl⟩
  smul_mem' := by
    rintro c _ ⟨T,hT,rfl⟩
    exact ⟨c • T,M.toSubalgebra.toSubmodule.smul_mem c hT,rfl⟩

variable {a u v ψ : H}

theorem invariant {T : H →L[ℂ] H} (ht : T ∈ M) (a v : H) :
    ∀ p ∈ (orbit M a v).topologicalClosure, both T p ∈ (orbit M a v).topologicalClosure := by
  let N := orbit M a v
  suffices (N.topologicalClosure : Set _) ⊆ (both T) ⁻¹' (N.topologicalClosure : Set _)
    from fun _ hp => this hp
  apply closure_minimal _ (N.isClosed_topologicalClosure.preimage (continuous_both T))
  rintro _ ⟨B,hB,rfl⟩
  exact N.le_topologicalClosure ⟨T*B,M.mul_mem ht hB,rfl⟩

def block (P : Pair H →L[ℂ] Pair H) : H →L[ℂ] H :=
  (ContinuousLinearMap.fst ℂ H H).comp (flat.toContinuousLinearMap.comp
    (P.comp (flat.symm.toContinuousLinearMap.comp (.inr ℂ H H))))

theorem block_commutes (N : Submodule ℂ (Pair H)) [N.HasOrthogonalProjection]
    (h : ∀ T ∈ M, ∀ p ∈ N, both T p ∈ N) :
    block N.starProjection ∈ (M : Set (H →L[ℂ] H)).centralizer := by
  intro T ht
  apply ContinuousLinearMap.ext
  intro z
  have e := commute N (h T ht) (h _ (star_mem ht)) (vec 0 z)
  have eq : both T (vec 0 z) = vec 0 (T z) := by
    change vec (T 0) (T z) = _
    rw [map_zero]
  rw [eq] at e
  exact congrArg (fun p : Pair H => p.ofLp.1) e.symm

omit [CompleteSpace H] in
theorem block_sign (N : Submodule ℂ (Pair H)) [N.HasOrthogonalProjection]
    (h : vec a v ∈ N) (k : vec u ψ ∈ Nᗮ)
    (eq : (⟪u,block N.starProjection ψ⟫_ℂ).re = (⟪a,block N.starProjection v⟫_ℂ).re) :
    vec u 0 ∈ Nᗮ := by
  let P := N.starProjection
  let i := fun z : H => vec z 0
  let j := fun z : H => vec 0 z
  have sum (x y : H) : vec x y = i x + j y := by
    apply WithLp.ofLp_injective
    change (x,y) = (x+(0:H),0+y)
    simp
  have du : P (j ψ) = -P (i u) := by
    have z : P (vec u ψ) = 0 := (N.starProjection_apply_eq_zero_iff).mpr k
    rw [sum,map_add] at z
    exact eq_neg_of_add_eq_zero_right z
  have da : P (i a) = vec a v - P (j v) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← map_add,← sum]
    exact starProjection_eq_self_iff.mpr h
  have re (b c : H) : (⟪P (j c),i b⟫_ℂ).re = (⟪b,block P c⟫_ℂ).re := by
    rw [WithLp.prod_inner_apply]
    change (⟪block P c,b⟫_ℂ + ⟪_,(0:H)⟫_ℂ).re = _
    rw [inner_zero_right,add_zero,← inner_conj_symm,Complex.conj_re]
  have sq (q : Pair H) : (⟪P q,q⟫_ℂ).re = ‖P q‖^2 := N.re_inner_starProjection_eq_normSq q
  change (⟪u,block P ψ⟫_ℂ).re = (⟪a,block P v⟫_ℂ).re at eq
  rw [← re,← re,du,inner_neg_left,neg_re,sq] at eq
  have e : ⟪P (j v),i a⟫_ℂ = ⟪j v,P (i a)⟫_ℂ := N.inner_starProjection_left_eq_right _ _
  have d : ⟪j v,vec a v⟫_ℂ = ⟪j v,j v⟫_ℂ := by simp [j,vec]
  have self : (⟪j v,j v⟫_ℂ).re = ‖j v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (j v)
  rw [e,da,inner_sub_right,d,sub_re,← inner_conj_symm (j v) (P (j v)),conj_re,sq,self] at eq
  apply (N.starProjection_apply_eq_zero_iff).mp
  change P (i u) = 0
  rw [← norm_eq_zero]
  have bound : ‖P (j v)‖ ≤ ‖j v‖ := N.norm_starProjection_apply_le _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) bound 2]
/-- Testing against the commutant separates the first term of the
orthogonality relation, independently of cyclicity. -/
theorem separate (h : ∀ T ∈ M, ⟪u,T a⟫_ℂ + ⟪ψ,T v⟫_ℂ = 0)
    (g : ∀ Y ∈ (M : Set (H →L[ℂ] H)).centralizer,
      (⟪u,Y ψ⟫_ℂ).re = (⟪a,Y v⟫_ℂ).re) :
    ∀ T ∈ M, ⟪u,T a⟫_ℂ = 0 := by
  let K := orbit M a v
  let N := K.topologicalClosure
  let : CompleteSpace N := K.isClosed_topologicalClosure.completeSpace_coe
  let : N.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace N
  have mem (T) (ht : T ∈ M) : vec (T a) (T v) ∈ N :=
    K.le_topologicalClosure ⟨T,ht,rfl⟩
  have hk : vec u ψ ∈ Nᗮ := by
    apply (N.mem_orthogonal' _).mpr
    have inc : (N : Set _) ⊆ {z | ⟪vec u ψ,z⟫_ℂ = 0} := by
      apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      rintro _ ⟨T,ht,rfl⟩
      exact h T ht
    exact fun z hz => inc hz
  have hc := block_commutes (M:=M) N (fun _ ht => invariant ht a v)
  have sep := block_sign N (a:=a) (v:=v) (mem 1 M.one_mem) hk (g _ hc)
  intro T ht
  have r := (N.mem_orthogonal' _).mp sep _ (mem T ht)
  simpa [vec] using r
end
end FromAxioms.RelativeGraph
