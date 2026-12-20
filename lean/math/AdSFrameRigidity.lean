import math.AdSRapidity

/-!
# Rigidity of the reconstructed distances

One distance table in a fixed finite-dimensional hyperbolic space
determines the labelled family up to a global isometry. There is no
spanning or independence requirement on the data.
-/
namespace Theory.Rapidity
noncomputable section
set_option autoImplicit false
open Real Submodule
open scoped InnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem same {x y : Rapidity E} (h : x.time = y.time) (e : x.vec = y.vec) : x = y := by
  cases x
  cases y
  simp_all only

def flip (y x : Rapidity E) : Rapidity E where
  time := pairing x y
  vec := -frame y x
  pos := pairing_pos x y
  unit := by rw [norm_neg, frame_norm_sq]; ring

theorem flip_pairing (y x z : Rapidity E) :
    pairing (flip y x) (flip y z) = pairing x z := by
  change pairing x y * pairing z y - ⟪-frame y x,-frame y z⟫_ℝ = _
  rw [inner_neg_left, inner_neg_right, neg_neg, frame_inner]
  ring

theorem flip_origin (y : Rapidity E) : flip y origin = y := by
  have h : pairing origin y = y.time := by simp [pairing,origin]
  apply same h
  change -frame y origin = y.vec
  rw [frame, h]
  simp [origin, (add_pos one_pos y.pos).ne']

theorem flip_twice (y x : Rapidity E) : flip y (flip y x) = x := by
  have h : pairing (flip y x) y = x.time := by
    calc
      _ = pairing (flip y x) (flip y origin) := by rw [flip_origin]
      _ = pairing x origin := flip_pairing _ _ _
      _ = x.time := by simp [pairing, origin]
  apply same h
  change -frame y (flip y x) = x.vec
  rw [frame, h]
  change -(-frame y x - ((pairing x y+x.time)/(1+y.time)) • y.vec) = _
  rw [frame, add_comm (pairing x y)]
  abel

def shift (y : Rapidity E) : Rapidity E ≃ᵢ Rapidity E :=
  IsometryEquiv.mk' (flip y) (flip y) (flip_twice y) (Isometry.of_dist_eq (fun x z =>
    congrArg arcosh (flip_pairing y x z)))

def rotate (T : E ≃ₗᵢ[ℝ] E) (x : Rapidity E) : Rapidity E :=
  ⟨x.time,T x.vec,x.pos,by rw [T.norm_map, x.unit]⟩

def rotation (T : E ≃ₗᵢ[ℝ] E) : Rapidity E ≃ᵢ Rapidity E :=
  IsometryEquiv.mk' (rotate T) (rotate T.symm)
    (fun x => same rfl (T.apply_symm_apply x.vec))
    (Isometry.of_dist_eq (fun x z => congrArg arcosh (show
      pairing (rotate T x) (rotate T z) = pairing x z by
        simp only [pairing, rotate, T.inner_map_map])))

variable [FiniteDimensional ℝ E]

theorem orthogonal_match (a b : I → E)
    (gram : ∀ i j, ⟪a i,a j⟫_ℝ = ⟪b i,b j⟫_ℝ) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (a i) = b i := by
  let G := span ℝ (Set.range fun i => (a i, b i))
  have aux (x : E × E) (hx : x ∈ G) (y : E × E) (hy : y ∈ G) :
      ⟪x.1,y.1⟫_ℝ = ⟪x.2,y.2⟫_ℝ := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem y h => obtain ⟨j,rfl⟩ := h; exact gram i j
      | zero => simp
      | add _ _ _ _ p q => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, p, q]
      | smul _ _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, h]
    | zero => simp
    | add _ _ _ _ p q => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, p, q]
    | smul _ _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, h]
  have eq (z : G) : ‖z.val.1‖ = ‖z.val.2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, aux _ z.property _ z.property]
  let P : G →ₗᵢ[ℝ] E := {
    toLinearMap := (LinearMap.fst ℝ E E).comp G.subtype
    norm_map' := fun x => by
      change ‖x.val.1‖ = ‖x.val‖
      rw [Prod.norm_def, eq x, max_self] }
  let Q : G →ₗᵢ[ℝ] E := {
    toLinearMap := (LinearMap.snd ℝ E E).comp G.subtype
    norm_map' := fun x => by
      change ‖x.val.2‖ = ‖x.val‖
      rw [Prod.norm_def, eq x, max_self] }
  let L := Q.comp P.equivRange.symm.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  let z : G := ⟨(a i,b i), subset_span ⟨i,rfl⟩⟩
  change L.extend (P.equivRange z).val = Q z
  rw [LinearIsometry.extend_apply]
  change Q (P.equivRange.symm (P.equivRange z)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem rigid (x y : I → Rapidity E)
    (e : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ T : Rapidity E ≃ᵢ Rapidity E, ∀ i, T (x i) = y i := by
  by_cases h : Nonempty I
  · obtain ⟨o⟩ := h
    have k (i j : I) : pairing (x i) (x j) = pairing (y i) (y j) := by
      rw [← cosh_dist, ← cosh_dist, e]
    obtain ⟨T,ht⟩ := orthogonal_match (fun i => frame (x o) (x i))
      (fun i => frame (y o) (y i)) (by
        intro i j
        rw [frame_inner, frame_inner, k, k, k])
    refine ⟨((shift (x o)).trans (rotation T)).trans (shift (y o)).symm,fun i => ?_⟩
    apply (shift (y o)).symm_apply_eq.mpr
    apply same (k i o)
    change T (-frame (x o) (x i)) = -frame (y o) (y i)
    rw [map_neg,ht]
  exact ⟨IsometryEquiv.refl _,fun i => (h ⟨i⟩).elim⟩

end
end Theory.Rapidity

