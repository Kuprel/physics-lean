import math.RelativeGraphBlock

/-!
# Bounded tests for an unbounded operator

The graph of a closed operator is a closed subspace of H ⊕ H.
Orthogonal projection onto it gives four bounded linear maps on H.
Transport of all four blocks by a unitary is equivalent to transport
of the entire graph, including the domain. This also works for a
closed linear relation, without assuming a densely defined adjoint.
-/

namespace Theory.GraphDictionary
noncomputable section
open DoubleCommutant Submodule
open RelativeGraph (vec)
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def inject : Bool → H →L[ℂ] Pair H
  | false => flat.symm.toContinuousLinearMap.comp (.inl ℂ H H)
  | true => flat.symm.toContinuousLinearMap.comp (.inr ℂ H H)

def read : Bool → Pair H →L[ℂ] H
  | false => (ContinuousLinearMap.fst ℂ H H).comp flat.toContinuousLinearMap
  | true => (ContinuousLinearMap.snd ℂ H H).comp flat.toContinuousLinearMap

theorem test (b : Bool) (x : H) (z : Pair H) :
    ⟪inject b x,z⟫_ℂ = ⟪x,read b z⟫_ℂ := by
  cases b
  · change ⟪vec x 0,z⟫_ℂ = ⟪x,z.ofLp.1⟫_ℂ
    simp [WithLp.prod_inner_apply,vec]
  change ⟪vec 0 x,z⟫_ℂ = ⟪x,z.ofLp.2⟫_ℂ
  simp [WithLp.prod_inner_apply,vec]

theorem decompose (z : Pair H) :
    inject false (read false z) + inject true (read true z) = z := by
  change vec z.ofLp.1 (0:H) + vec 0 z.ofLp.2 = z
  apply WithLp.ofLp_injective
  simp [vec]
  rfl

theorem parts {u v : Pair H} (e : ∀ b, read b u = read b v) : u = v :=
  (decompose u).symm.trans (by rw [e,e,decompose])

theorem inject_norm (b : Bool) (x : H) : ‖inject b x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),test]
  cases b <;> rfl

theorem read_bound (b : Bool) (z : Pair H) : ‖read b z‖ ≤ ‖z‖ := by
  by_cases e : read b z = 0
  · rw [e,norm_zero]
    exact norm_nonneg _
  have h := norm_inner_le_norm (𝕜 := ℂ) (inject b (read b z)) z
  rw [test,inner_self_eq_norm_sq_to_K,inject_norm] at h
  rw [norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr e)

def lift (A : H →L[ℂ] K) : Pair H →L[ℂ] Pair K :=
  flat.symm.toContinuousLinearMap.comp ((A.prodMap A).comp flat.toContinuousLinearMap)

theorem lift_vec (A : H →L[ℂ] K) (x y : H) :
    lift A (vec x y) = vec (A x) (A y) := rfl

theorem lift_inject (A : H →L[ℂ] K) (b : Bool) (x : H) :
    lift A (inject b x) = inject b (A x) := by
  cases b
  · change vec (A x) (A 0) = vec (A x) 0
    rw [map_zero]
  change vec (A 0) (A x) = vec 0 (A x)
  rw [map_zero]

theorem read_lift (A : H →L[ℂ] K) (b : Bool) (z : Pair H) :
    read b (lift A z) = A (read b z) := by cases b <;> rfl

variable (G : Submodule ℂ (Pair H)) [G.HasOrthogonalProjection]

def block (b c : Bool) : H →L[ℂ] H :=
  (read b).comp (G.starProjection.comp (inject c))

theorem contraction (b c : Bool) (x : H) : ‖block G b c x‖ ≤ ‖x‖ :=
  (read_bound b _).trans ((G.norm_starProjection_apply_le (inject c x)).trans
    (inject_norm c x).le)

theorem paired (b c : Bool) (x y : H) :
    ⟪block G b c x,y⟫_ℂ = ⟪x,block G c b y⟫_ℂ := by
  change ⟪read b (G.starProjection (inject c x)),y⟫_ℂ =
    ⟪x,read c (G.starProjection (inject b y))⟫_ℂ
  rw [← test,← G.inner_starProjection_left_eq_right,← inner_conj_symm,← test b y,inner_conj_symm]

variable (F : Submodule ℂ (Pair K)) [F.HasOrthogonalProjection]

theorem blocks (A : H →L[ℂ] K) :
    (∀ b c x, A (block G b c x) = block F b c (A x)) ↔
    ∀ z, lift A (G.starProjection z) = F.starProjection (lift A z) := by
  constructor
  · intro h
    have row (c : Bool) (x : H) :
        lift A (G.starProjection (inject c x)) = F.starProjection (lift A (inject c x)) := by
      apply parts
      intro b
      rw [read_lift,lift_inject]
      exact h b c x
    intro z
    rw [← decompose z,map_add,map_add,row,row,map_add,map_add]
  intro h b c x
  change A (read b (G.starProjection (inject c x))) = read b (F.starProjection (inject c (A x)))
  rw [← read_lift,h,lift_inject]

abbrev transport (U : H ≃ₗᵢ[ℂ] K) := lift U.toLinearIsometry.toContinuousLinearMap

theorem lift_inner (U : H ≃ₗᵢ[ℂ] K) (z : Pair K) (w : Pair H) :
    ⟪z,transport U w⟫_ℂ = ⟪transport U.symm z,w⟫_ℂ := by
  change ⟪z,vec (U w.ofLp.1) (U w.ofLp.2)⟫_ℂ =
    ⟪vec (U.symm z.ofLp.1) (U.symm z.ofLp.2),w⟫_ℂ
  simp [WithLp.prod_inner_apply,vec,LinearIsometryEquiv.inner_map_eq_flip]

theorem cancel (U : H ≃ₗᵢ[ℂ] K) (z : Pair K) :
    transport U (transport U.symm z) = z := by
  apply parts
  intro b
  rw [transport,transport,read_lift,read_lift]
  exact U.apply_symm_apply _

/-- Conjugating bounded maps is enough to transport both directions of
the graph relation. No choice of a value off the domain is involved. -/
theorem equivalence (U : H ≃ₗᵢ[ℂ] K) :
    (∀ b c x, U (block G b c x) = block F b c (U x)) ↔
      ∀ z, z ∈ G ↔ transport U z ∈ F := by
  rw [show (∀ b c x, U (block G b c x) = block F b c (U x)) ↔
    ∀ z, transport U (G.starProjection z) = F.starProjection (transport U z)
    from blocks G F U.toLinearIsometry.toContinuousLinearMap]
  constructor
  · intro h z
    have inj : Function.Injective (transport U) := Function.LeftInverse.injective
      (g := transport U.symm) (fun w => cancel U.symm w)
    rw [← starProjection_eq_self_iff,← starProjection_eq_self_iff,← h,inj.eq_iff]
  intro h z
  symm
  apply eq_starProjection_of_mem_orthogonal ((h _).mp (G.starProjection_apply_mem z))
  rw [← map_sub]
  apply (F.mem_orthogonal _).mpr
  intro w hw
  have k : transport U.symm w ∈ G := (h _).mpr (by rw [cancel]; exact hw)
  rw [lift_inner]
  exact (G.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal z) _ k


def SingleValued (G : Submodule ℂ (Pair H)) : Prop :=
  ∀ y : H, vec 0 y ∈ G → y = 0

omit [G.HasOrthogonalProjection] in
theorem unique_value (h : SingleValued G) {x y z : H}
    (a : vec x y ∈ G) (b : vec x z ∈ G) : y = z := by
  have e : vec x y - vec x z = vec 0 (y-z) := by
    apply WithLp.ofLp_injective
    simp [vec]
  exact sub_eq_zero.mp (h _ (e ▸ G.sub_mem a b))

/-- A subspace invariant under all four blocks also reduces the underlying
operator. In particular it contains the image of each of its domain vectors. -/
theorem invariant (h : SingleValued G) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (inv : ∀ b c, ∀ x ∈ S, block G b c x ∈ S)
    {x y : H} (hx : x ∈ S) (hy : vec x y ∈ G) : y ∈ S := by
  have commute (b c : Bool) (z : H) :
      S.starProjection (block G b c z) = block G b c (S.starProjection z) := by
    apply eq_starProjection_of_mem_orthogonal (inv b c _ (S.starProjection_apply_mem z))
    rw [← map_sub]
    apply (S.mem_orthogonal _).mpr
    intro v hv
    rw [← paired]
    exact (S.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal z) _ (inv c b v hv)
  have e := (blocks G G S.starProjection).mp commute (vec x y)
  rw [starProjection_eq_self_iff.mpr hy,lift_vec,starProjection_eq_self_iff.mpr hx] at e
  exact starProjection_eq_self_iff.mp (unique_value G h (starProjection_eq_self_iff.mp e.symm) hy)

end
end Theory.GraphDictionary
