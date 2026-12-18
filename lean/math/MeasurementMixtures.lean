import math.OperationalProperties
import math.JointProducts
import math.StarGates
import math.SiteAxes
import math.QuantumLinks

/-!
# Exact measurement mixtures in finite registers
We obtain random mixtures of tests using state and
gate reconstruction separately from the project's theorem on all measurements.
-/
namespace Theory.MeasurementMixtures
open Theory Matrix
open Theory.StateAutomorphisms Theory.KadisonWigner Theory.UnitaryActions
open Theory.StateEffects Theory.ModelOperations Theory.LevelFace
open Theory.StateCount Theory.ManyTables Theory.QuantumTheory
open Theory.ManyBits
open scoped ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

section Gram
abbrev Sq (ι : Type) := Matrix ι ι ℂ
abbrev Vec (ι : Type) := EuclideanSpace ℂ ι
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem extend {A B : Vec ι →ₗ[ℂ] Vec ι} (h : ∀ x, ‖A x‖ = ‖B x‖) :
    ∃ U : Vec ι →ₗᵢ[ℂ] Vec ι, ∀ x, U (A x) = B x := by
  obtain ⟨T,hT⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  have hr (y : LinearMap.range A) : A (T y) = y :=
    congrArg Subtype.val (DFunLike.congr_fun hT y)
  let u : LinearMap.range A →ₗᵢ[ℂ] Vec ι :=
    { toLinearMap := B.comp T
      norm_map' := fun y => by
        change ‖B (T y)‖ = _
        rw [← h,hr]
        rfl }
  refine ⟨u.extend,fun x => ?_⟩
  refine (u.extend_apply (A.rangeRestrict x)).trans ?_
  change B (T (A.rangeRestrict x)) = B x
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,← h,map_sub,hr]
  simp

theorem comp (A B : Sq ι) (v : Vec ι) :
    toEuclideanLin (A*B) v = toEuclideanLin A (toEuclideanLin B v) := by
  unfold toEuclideanLin
  rw [toLpLin_apply,toLpLin_apply,toLpLin_apply,
    WithLp.ofLp_toLp,mulVec_mulVec]

theorem unitary_matrix (U : Vec ι →ₗᵢ[ℂ] Vec ι) :
    let M := (toEuclideanLin.symm U.toLinearMap : Sq ι)
    Mᴴ * M = 1 := by
  intro M
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  rw [comp,toEuclideanLin_conjTranspose_eq_adjoint,show toEuclideanLin M = U.toLinearMap
    from LinearEquiv.apply_symm_apply ..]
  apply ext_inner_left ℂ
  intro w
  rw [LinearMap.adjoint_inner_right,toEuclideanLin,toLpLin_apply,one_mulVec,WithLp.toLp_ofLp]
  exact U.inner_map_map w v

theorem gram {A B : Sq ι} (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Sq ι, Uᴴ * U = 1 ∧ U * A = B := by
  have he (x : Vec ι) : ‖toEuclideanLin A x‖ = ‖toEuclideanLin B x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint,← toEuclideanLin_conjTranspose_eq_adjoint,
      ← comp,← comp,h]
  obtain ⟨u,hu⟩ := extend he
  refine ⟨_,unitary_matrix u,toEuclideanLin.injective (LinearMap.ext fun x => ?_)⟩
  rw [comp,LinearEquiv.apply_symm_apply]
  exact hu x
end Gram

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Extend a rectangular isometry from a prescribed block. -/
theorem complete (e : α ↪ β) {V : Matrix β α ℂ} (hv : Vᴴ * V = 1) :
    ∃ U : Matrix β β ℂ, Uᴴ * U = 1 ∧ U * inclusion e = V := by
  let I := inclusion e
  have hi : Iᴴ * I = 1 := isometry e
  have h : (I * Iᴴ)ᴴ * (I * Iᴴ) = (V * Iᴴ)ᴴ * (V * Iᴴ) := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Iᴴ I,← Matrix.mul_assoc Vᴴ V,hi,hv,Matrix.one_mul]
  obtain ⟨U,hu,he⟩ := gram h
  refine ⟨U,hu,?_⟩
  have he' := congrArg (fun M => M * I) he
  simpa only [Matrix.mul_assoc,hi,Matrix.mul_one] using he'

omit [DecidableEq α] in
/-- Disjoint copies of the small system inside the larger basis. -/
theorem disjoint_copy (e : α ↪ β) (h : 2 * Fintype.card α ≤ Fintype.card β) :
    ∃ f : α ↪ β, (inclusion e)ᴴ * inclusion f = 0 := by
  classical
  have hc : Fintype.card α ≤ Fintype.card ↥((Set.range e)ᶜ : Set β) := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective e e.injective)]
    omega
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : α ↪ β := d.trans (Function.Embedding.subtype _)
  have hd (i j : α) : e i ≠ f j := fun hh => (d j).property ⟨i,hh⟩
  refine ⟨f,?_⟩
  ext i j
  simp [Matrix.mul_apply,inclusion]
  exact (hd i j).symm

theorem factor {E : Matrix α α ℂ} (he : E.PosSemidef) :
    ∃ A : Matrix α α ℂ, Aᴴ * A = E := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr he)
  exact ⟨A,hA.symm⟩

/-- A binary effect can be read as a sharp block after one unitary. -/
theorem dilate (e : α ↪ β) (h : 2 * Fintype.card α ≤ Fintype.card β)
    {E : Matrix α α ℂ} (he : Effect E) :
    ∃ U : Matrix β β ℂ, Uᴴ * U = 1 ∧ ∀ X : Matrix α α ℂ,
    (block e (conjN U (padN e X))).trace.re = odds E X := by
  obtain ⟨f,hf⟩ := disjoint_copy e h
  obtain ⟨A,hA⟩ := factor he.1
  obtain ⟨B,hB⟩ := factor he.2
  have hfe : (inclusion f)ᴴ * inclusion e = 0 := by
    simpa using congrArg Matrix.conjTranspose hf
  let V := inclusion e * A + inclusion f * B
  have ea : (inclusion e)ᴴ * V = A := by
    dsimp only [V]
    rw [Matrix.mul_add,← Matrix.mul_assoc,isometry,← Matrix.mul_assoc,hf,
      Matrix.one_mul,Matrix.zero_mul,add_zero]
  have fb : (inclusion f)ᴴ * V = B := by
    dsimp only [V]
    rw [Matrix.mul_add,← Matrix.mul_assoc,hfe,← Matrix.mul_assoc,isometry,Matrix.one_mul,
      Matrix.zero_mul,zero_add]
  have hv : Vᴴ * V = 1 := by
    conv => lhs; lhs; unfold V
    rw [conjTranspose_add,Matrix.add_mul,conjTranspose_mul,conjTranspose_mul,
      Matrix.mul_assoc,ea,Matrix.mul_assoc,fb,hA,hB,add_sub_cancel]
  obtain ⟨U,hu,heq⟩ := complete e hv
  refine ⟨U,hu,fun X => ?_⟩
  rw [block_conj,block_apply,Matrix.mul_assoc,heq,ea]
  change (A * X * Aᴴ).trace.re = (E * X).trace.re
  rw [trace_mul_comm,← Matrix.mul_assoc,hA]

section Embeddings
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {L : Operations V} {R : Operations W} {C : W →ₗ[ℝ] Matrix β β ℂ}

/-- Bookkeeping of the state chart and restriction of ordinary tests.
No assumption on physically available mixtures of tests. -/
structure Slice (L : Operations V) (R : Operations W) (C : W →ₗ[ℝ] Matrix β β ℂ)
    (D : V →ₗ[ℝ] Matrix α α ℂ) (e : α ↪ β) (j : V →ₗ[ℝ] W) : Prop where
  states : Set.BijOn D L.states (densities α)
  inside : Set.MapsTo j L.states R.states
  chart : ∀ x ∈ L.states, C (j x) = padN e (D x)
  restrictTest : ∀ f ∈ R.effects, ∃ g ∈ L.effects, ∀ x ∈ L.states, f (j x) = g x
end Embeddings

variable {F : ℕ → StateCount.System} (O : Family F)

open Theory.OmitOutcome

omit [Fintype β] in
theorem pad_diag (e : α ↪ β) (X : Matrix α α ℂ) (i : α) :
    padN e X (e i) (e i) = X i i := by
  simp [pad_apply,inclusion,Matrix.mul_apply,e.injective.eq_iff]

omit [Fintype β] in
theorem pad_comp {γ : Type} [Fintype γ] [DecidableEq γ]
    (a : γ ↪ α) (e : α ↪ β) (X : Matrix γ γ ℂ) :
    padN e (padN a X) = padN (a.trans e) X := by
  have h : inclusion (a.trans e) = inclusion e * inclusion a := by
    ext i j
    simp [inclusion,Matrix.mul_apply]
  simp only [pad_apply,h,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq α] in
/-- The weighted span carries no invisible coordinates. This uses only
the base representation of normalized preparations and the chart on it. -/
theorem faithful {S : StateCount.System} (w : Apart.Weight S)
    {D : S.Space →ₗ[ℝ] Matrix α α ℂ}
    (hd : Set.BijOn D (Apart.base w) (densities α)) : Function.Injective D := by
  have tr (x) (hx : x ∈ S.cone) : (D x).trace.re = w.total x := by
    by_cases h : x = 0
    · simp [h]
    obtain ⟨a,ha,ea⟩ := Apart.normalize w hx h
    conv => lhs; rw [ea,map_smul,Matrix.trace_smul,(hd.mapsTo ha).2]
    simp
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := S.difference v
  have he : D x = D y := sub_eq_zero.mp (by rw [← map_sub]; exact hv)
  have ht : w.total x = w.total y := by rw [← tr x hx,← tr y hy,he]
  have hn (a) (ha : a ∈ S.cone) (hz : w.total a = 0) : a = 0 :=
    Classical.byContradiction fun h => (w.pos _ ha h).ne' hz
  change x - y = 0
  by_cases h0 : w.total x = 0
  · rw [hn x hx h0,hn y hy (ht.symm.trans h0),sub_self]
  obtain ⟨a,ha,ea⟩ := Apart.normalize w hx (fun t => h0 (by simp [t]))
  obtain ⟨b,hb,eb⟩ := Apart.normalize w hy (fun t => h0 (by simp [ht,t]))
  have ab : a = b := by
    apply hd.injOn ha hb
    rw [ea,eb,map_smul,map_smul,← ht] at he
    exact smul_right_injective _ h0 he
  rw [ea,eb,← ht,ab,sub_self]

/-- Preparation chart and operational availability of every bounded
linear probability rule. No extension of a smaller test was assumed. -/
def Charted (N : ℕ) : Prop :=
  ∃ D : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ,
    Set.BijOn D (O N).states (densities (Fin N)) ∧
    ∀ g : Module.Dual ℝ (F N).Space, Set.MapsTo g (O N).states (Set.Icc 0 1) →
      g ∈ (O N).effects
end
end Theory.MeasurementMixtures
