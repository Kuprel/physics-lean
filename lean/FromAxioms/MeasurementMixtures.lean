import FromAxioms.SourceNode
import FromAxioms.Reconstruction

/-!
# Exact measurement mixtures in finite registers
We obtain random mixtures of tests using state and
gate reconstruction separately from the project's theorem on all measurements.
-/
namespace FromAxioms.MeasurementMixtures
open FromAxioms Matrix
open FromAxioms.StateAutomorphisms FromAxioms.KadisonWigner FromAxioms.UnitaryActions
open FromAxioms.StateEffects FromAxioms.ModelOperations FromAxioms.LevelFace
open FromAxioms.StateCount FromAxioms.ManyTables FromAxioms.QuantumTheory
open FromAxioms.ManyBits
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

/-- The part of A3 needed in a register. -/
abbrev Before (R : Operations W) : Prop := SourceNode.A3 R

/-- Bookkeeping of the state chart and restriction of ordinary tests.
No assumption on physically available mixtures of tests. -/
structure Slice (L : Operations V) (R : Operations W) (C : W →ₗ[ℝ] Matrix β β ℂ)
    (D : V →ₗ[ℝ] Matrix α α ℂ) (e : α ↪ β) (j : V →ₗ[ℝ] W) : Prop where
  states : Set.BijOn D L.states (densities α)
  inside : Set.MapsTo j L.states R.states
  chart : ∀ x ∈ L.states, C (j x) = padN e (D x)
  restrictTest : ∀ f ∈ R.effects, ∃ g ∈ L.effects, ∀ x ∈ L.states, f (j x) = g x

variable {D : V →ₗ[ℝ] Matrix α α ℂ} {e : α ↪ β} {j : V →ₗ[ℝ] W}

omit [DecidableEq α] in
theorem block_read (hr : SourceNode.A6 R C) (e : α ↪ β) :
    ∃ f ∈ R.effects, ∀ x ∈ R.states, f x = (block e (C x)).trace.re := by
  classical
  obtain ⟨f,hf,eq⟩ := hr (fun i => if i ∈ Set.range e then 1 else 0)
    (by intro; split <;> simp)
  refine ⟨f,hf,fun x hx => ?_⟩
  have filt : Finset.univ.filter (fun i => i ∈ Set.range e) = Finset.univ.image e := by
    ext
    simp [Set.mem_range]
  rw [eq x hx]
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,filt,
    Finset.sum_image e.injective.injOn,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [block_apply,inclusion,Matrix.mul_apply]

/-- The smaller apparatus can implement any matrix effect with a single
unitary, an ordinary readout and restriction to the smaller system. -/
theorem realize (s : Slice L R C D e j)
    (hsize : 2 * Fintype.card α ≤ Fintype.card β)
    (hr : SourceNode.A6 R C) (hb : Before R)
    (hg : AllGates (densities β) (changes R C))
    {E : Matrix α α ℂ} (he : Effect E) :
    ∃ f ∈ L.effects, ∀ x ∈ L.states, f x = odds E (D x) := by
  obtain ⟨U,hu,heq⟩ := dilate e hsize he
  obtain ⟨_,⟨g,hg',act⟩,agree⟩ := hg _ hu
  obtain ⟨f,hf,read⟩ := block_read hr e
  obtain ⟨a,ha,ra⟩ := s.restrictTest _ (hb g hg' f hf)
  refine ⟨a,ha,fun x hx => ?_⟩
  have hj := s.inside hx
  have hy : C (j x) ∈ densities β := by rw [s.chart x hx]; exact pad_mem _ (s.states.mapsTo hx)
  rw [← ra x hx,LinearMap.comp_apply,read _ (moves R hg' hj),← act _ hj,agree hy,
    s.chart x hx,heq]

end Embeddings

/-- Only A15 and A16, at each one-outcome omission. The same embedding
must give the face and pull the tests back. -/
structure Omission {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : Operations V) (R : Operations W)
    (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W) : Prop where
  identify : SourceNode.A15 L R p j
  restrictTest : SourceNode.A16 L R j

variable {F : ℕ → StateCount.System} (O : Family F)
def Faces : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space),
    (∀ i, x i ∈ (O (k+1)).states) → (∀ i, p i ∈ (O (k+1)).effects) →
    (∀ i j, p i (x j) = if i = j then 1 else 0) →
    (∀ y ∈ (O (k+1)).states, ∑ i, p i y = 1) →
    ∃ j, Omission (O k) (O (k+1)) (p 0) j

open FromAxioms.OmitOutcome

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

/-- One step down the ladder. Only ordinary coordinate questions are
required on the original register. -/
theorem step (h : Faces O) {k m : ℕ} (hk : 1 ≤ k) (d : α ≃ Fin (k+1))
    {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ} (hr : SourceNode.A6 (O m) C)
    {D : (F (k+1)).Space →ₗ[ℝ] Matrix α α ℂ}
    {e : α ↪ β} {j : (F (k+1)).Space →ₗ[ℝ] (F m).Space}
    (s : Slice (O (k+1)) (O m) C D e j) :
    ∃ (D' : (F k).Space →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ) (e' : Fin k ↪ β) (j' : (F k).Space →ₗ[ℝ] (F m).Space),
      Slice (O k) (O m) C D' e' j' := by
  have hb (i : Fin (k+1)) : basisP (d.symm i) ∈ densities α := ketbra_mem (by simp)
  choose x hx ex using fun i => s.states.surjOn (hb i)
  have single (i : Fin (k+1)) : ∃ p ∈ (O (k+1)).effects,
      ∀ y ∈ (O (k+1)).states, p y = (D y (d.symm i) (d.symm i)).re := by
    obtain ⟨f,hf,hf'⟩ := hr (fun a => if a = e (d.symm i) then 1 else 0)
      (by intro; split <;> simp)
    obtain ⟨g,hg,eq⟩ := s.restrictTest _ hf
    refine ⟨g,hg,fun y hy => ?_⟩
    rw [← eq y hy,hf' _ (s.inside hy),s.chart y hy]
    simp [pad_diag]
  choose p hp hp' using single
  have ha (i j) : p i (x j) = if i = j then 1 else 0 := by
    rw [hp' _ _ (hx j),ex j]
    simp [basisP_eq,Matrix.single_apply,d.symm.injective.eq_iff,eq_comm]
    split <;> simp
  have hs (y) (hy : y ∈ (O (k+1)).states) : ∑ i, p i y = 1 := by
    simp only [hp' _ y hy,← Complex.re_sum]
    rw [d.symm.sum_comp (fun i => D y i i)]
    exact congrArg Complex.re (s.states.mapsTo hy).2
  obtain ⟨t,ht⟩ := h k hk x p hx hp ha hs
  let a := keep d
  have face : ⇑t '' (O k).states = {y ∈ (O (k+1)).states | (D y * outside a).trace = 0} := by
    rw [ht.identify.2]
    ext y
    simp only [Set.mem_ofPred_eq,a,lost]
    refine and_congr_right fun hy => ?_
    rw [hp' _ y hy]
    have h0 := (Complex.nonneg_iff.mp ((s.states.mapsTo hy).1.diag_nonneg
      (i := d.symm 0))).2
    exact ⟨fun h' => Complex.ext h' h0.symm,fun h' => congrArg Complex.re h'⟩
  let L := block a ∘ₗ D ∘ₗ t
  have hj {x} (hx : x ∈ (O k).states) : t x ∈ (O (k+1)).states :=
    (face.subset ⟨x,hx,rfl⟩).1
  have eq (x) (hx : x ∈ (O k).states) : L x ∈ densities (Fin k) ∧ padN a (L x) = D (t x) := by
    have hm : D (t x) ∈ levelsFace a :=
      ⟨s.states.mapsTo (hj hx),(face.subset ⟨x,hx,rfl⟩).2⟩
    rw [levelsFace_eq] at hm
    obtain ⟨X,hX,he⟩ := hm
    change block a (D (t x)) ∈ _ ∧ padN a (block a (D (t x))) = _
    rw [← he,block_pad]
    exact ⟨hX,rfl⟩
  have ho : Set.BijOn L (O k).states (densities (Fin k)) := by
    refine ⟨fun x hx => (eq x hx).1,fun x hx y hy he => ?_,?_⟩
    · exact ht.identify.1 hx hy (s.states.injOn (hj hx) (hj hy)
        (by rw [← (eq x hx).2,← (eq y hy).2,he]))
    intro X hX
    obtain ⟨y,hy,hy'⟩ := s.states.surjOn (pad_mem a hX)
    have hm : y ∈ ⇑t '' (O k).states := face.symm.subset ⟨hy,by rw [hy',pad_outside,trace_zero]⟩
    obtain ⟨x,hx,rfl⟩ := hm
    exact ⟨x,hx,pad_injective a ((eq x hx).2.trans hy')⟩
  refine ⟨L,a.trans e,j ∘ₗ t,ho,fun x hx => s.inside (hj hx),?_,?_⟩
  · intro x hx
    rw [LinearMap.comp_apply,s.chart _ (hj hx),← (eq x hx).2,pad_comp]
  · intro f hf
    obtain ⟨g,hg,eg⟩ := s.restrictTest f hf
    obtain ⟨u,hu,eu⟩ := ht.restrictTest g hg
    exact ⟨u,hu,fun x hx => (eg _ (hj hx)).trans (eu _ hx)⟩

theorem descend (h : Faces O) {N m : ℕ} (hn : 1 ≤ N) (hm : N < m)
    (d : β ≃ Fin m) {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ}
    (hr : SourceNode.A6 (O m) C) (hs : Set.BijOn C (O m).states (densities β)) :
    ∃ (D : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (e : Fin N ↪ β)
      (j : (F N).Space →ₗ[ℝ] (F m).Space), Slice (O N) (O m) C D e j := by
  have start : Slice (O m) (O m) C C (Function.Embedding.refl β) LinearMap.id := by
    refine ⟨hs,fun _ hx => hx,?_,fun f hf => ⟨f,hf,fun _ _ => rfl⟩⟩
    have he : inclusion (Function.Embedding.refl β) = 1 := by
      ext i j
      simp [inclusion,Matrix.one_apply]
    intro x _
    simp [pad_apply,he]
  have down (k : ℕ) (hk : N ≤ k)
      (s : ∃ (D : (F k).Space →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ) (e : Fin k ↪ β)
      (j : (F k).Space →ₗ[ℝ] (F m).Space), Slice (O k) (O m) C D e j) :
      ∃ (D : (F N).Space →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (e : Fin N ↪ β)
      (j : (F N).Space →ₗ[ℝ] (F m).Space), Slice (O N) (O m) C D e j := by
    induction k, hk using Nat.le_induction with
    | base => exact s
    | succ k hk ih =>
      obtain ⟨D,e,j,sl⟩ := s
      exact ih (step O h (hn.trans hk) (Equiv.refl _) hr sl)
  cases m with
  | zero => omega
  | succ k => exact down k (by omega) (step O h (by omega) d hr start)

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

theorem charted (hf : Faces O) {N m : ℕ} (hn : 1 ≤ N)
    (w : Apart.Weight (F N)) (hw : (O N).states = Apart.base w)
    (hm : 2*N ≤ m) (d : β ≃ Fin m) {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ}
    (hr : SourceNode.A6 (O m) C) (hb : Before (O m))
    (hs : Set.BijOn C (O m).states (densities β))
    (hg : AllGates (densities β) (changes (O m) C)) :
    Charted O N := by
  obtain ⟨D,e,j,s⟩ := descend O hf hn (show N < m by omega) d hr hs
  have hi := faithful w (D := D) (hw ▸ s.states)
  have inv (x) : D.leftInverse (D x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) _
  have size : 2 * Fintype.card (Fin N) ≤ Fintype.card β := by
    rw [Fintype.card_congr d,Fintype.card_fin,Fintype.card_fin]
    exact hm
  refine ⟨D,s.states,?_⟩
  intro g hgvalid
  let L := (g ∘ₗ D.leftInverse).toAffineMap
  have eval (x) : L (D x) = g x := by change g (D.leftInverse (D x)) = _; rw [inv]
  have valid : Set.MapsTo L (densities (Fin N)) (Set.Icc (0:ℝ) 1) := by
    intro X hX
    obtain ⟨x,hx,rfl⟩ := s.states.surjOn hX
    rw [eval]
    exact hgvalid hx
  obtain ⟨E,hE,he⟩ := affine_effect L valid
  obtain ⟨f,hf',ef⟩ := realize s size hr hb hg hE
  have agree (x) (hx : x ∈ Apart.base w) : f x = g x := by
    rw [← hw] at hx
    rw [ef _ hx,← he (s.states.mapsTo hx),eval]
  have scaled (x) (hx : x ∈ (F N).cone) : f x = g x := by
    by_cases h : x = 0
    · simp [h]
    obtain ⟨y,hy,ey⟩ := Apart.normalize w hx h
    rw [ey,map_smul,map_smul,agree y hy]
  have eq : f = g := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,hu,v,hv,rfl⟩ := (F N).difference x
    rw [map_sub,map_sub,scaled _ hu,scaled _ hv]
  rwa [← eq]

section RegisterProof
open FromAxioms.ThreeDimensions FromAxioms.Turns FromAxioms.TwoBits
open FromAxioms.PairTables FromAxioms.PairFromModel FromAxioms.QubitFromModel
open FromAxioms.PairGates FromAxioms.PairWigner FromAxioms.ManyBitPauli
open FromAxioms.RegisterModel FromAxioms.LocalExperiments
variable {T : Tables F} {b : Sites F}
  {D : Changes} {J : Chart} {O : Family F}

/-- Operational meaning of a register in the two calibrated port conventions.
The matrix encodes the readings linearly. It need not yet be positive. -/
structure Equipment (T : Tables F) (b : Sites F) (D : Changes) (J : Chart) (O : Family F) :
    Prop where
  states : ∀ n, 1 ≤ n → (O (size n)).states = preparations T b n
  read : ∀ n, 1 ≤ n → SourceNode.A6 (O (size n)) (matrix T b n)
  before : ∀ n, 1 ≤ n → SourceNode.A3 (O (size n))
  pair : SourceNode.A14 T O b D J

variable {V G H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [Group H] {ρ : G →* (V →L[ℝ] V)} {S : Set V}
  (M : Model ρ S F H) (O : Family F)

/-- A laboratory connects the same pair of ports at all sizes. The
choice between the two chart conventions is made by the pair theorem. -/
def Wiring (K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)) : Prop :=
  ∀ J, Orientation J → ⇑J '' M.states K = qubitPairs →
    Equipment M.tables (SiteAxes.sites M.chart M.inside K J) (M.changes K) J O

theorem from_pair {K : V ≃ᵃ[ℝ] (Coord 2 → ℝ)} (hk : Coordinates M K)
    (he : SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (hp : QuantumLinks.PairPaths (M.states K) (M.changes K))
    (hw : Wiring M O K)
    (hf : Faces O) (N : ℕ) (hN : 1 ≤ N) (w : Apart.Weight (F N))
    (hw' : (O N).states = Apart.base w) : Charted O N := by
  have hn := weight_nonneg_of_products hk.products
  have hr := QuantumLinks.reaches_of_paths hp hn hk.prepared
  obtain ⟨J,ho,hj⟩ := choose_chart (pair_of_coordinates M hk he hr)
  have hs := SphereThree.rotationsThree_subset hk.group
  have hl : LocalRotations (M.changes K) :=
    fun A hA B hB => hk.local_mem A (hs hA) B (hs hB)
  have hg : ∀ T ∈ M.changes K, T '' M.states K = M.states K :=
    fun _ hT => pairGroup_preserves _ _ K M.inside M.action hT
  have hsc : PairLength.SwapAndCnot (linearMaps (M.changes K)) := by
    refine SwapCnot.swapAndCnot_of_extension hn hk.prepared ?_ ?_ he
    · rintro g ⟨T,hT,ht⟩
      rw [← ht]
      exact hg T hT
    · intro A hA B hB
      obtain ⟨T,hT,ht⟩ := hl A hA B hB
      exact ⟨T,hT,funext ht⟩
  have hd := fun (U : Mat) (hu : Uᴴ * U = 1) => unitary_mem ho hj hl hg hsc hu

  let b := SiteAxes.sites M.chart M.inside K J
  have dev := hw J ho hj
  obtain ⟨hst,hgate⟩ := OperationalRegisters.states_and_gates hd
    (zero_site hk.ball (SiteAxes.aligned M.chart M.inside K J)) dev.states dev.read dev.pair N hN
  have bound : 2*N ≤ size N := by
    rw [size,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ (N.lt_two_pow_self.le)
  refine charted O hf hN w hw' bound (number N) (dev.read N hN) (dev.before N hN)
    ?_ hgate
  exact ⟨fun x hx => hst.subset ⟨x,hx,rfl⟩,
    (matrix_injective M.tables b N).injOn, hst.symm.subset⟩

variable [IsTopologicalGroup G] [CompactSpace G]
open FromAxioms.BitCoords FromAxioms.Symmetries
/-- State and test identification for any positive number of levels of the finite model, with the
same pair hypotheses used for state and gate reconstruction. -/
theorem all_charts (hf : Faces O)
    (base : ∀ N, 1 ≤ N → ∃ w : Apart.Weight (F N), (O N).states = Apart.base w)
    (ext : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Wiring M O K) :
    ∀ N, 1 ≤ N → Charted O N := by
  obtain ⟨n,K,hk⟩ := model_meets_pair_hypotheses M
  have hn : n = 2 := Nat.succ.inj (hk.three SphereRecovery.turns_from_transitivity)
  subst n
  intro N hN
  obtain ⟨w,hw⟩ := base N hN
  exact from_pair M O hk (ext K hk) (paths K hk) (wire K hk) hf N hN w hw

/-- Exact test mixtures follow at all positive finite sizes. -/
theorem measurement_mixtures (hf : Faces O)
    (base : ∀ N, 1 ≤ N → ∃ w : Apart.Weight (F N), (O N).states = Apart.base w)
    (ext : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Wiring M O K) :
    ∀ N, 1 ≤ N → SourceNode.measurement_mixtures (O N) := by
  intro N hN a ha b hb p q hp hq hpq
  obtain ⟨_,_,all⟩ := all_charts M O hf base ext paths wire N hN
  apply all
  intro x hx
  exact (convex_Icc (0 : ℝ) 1) ((O N).valid a ha hx) ((O N).valid b hb hx) hp hq hpq

/-- Retain just the state and restriction data from a completed system. -/
theorem faces_of_subspaces (h : OmitOutcome.FullSubspaces O) : Faces O := by
  intro k hk x p hx hp hxp hsum
  obtain ⟨j,sub⟩ := h k hk x p hx hp hxp hsum
  exact ⟨j,⟨sub.faithful,sub.face⟩,sub.restrictTest⟩

/-- The existing reconstruction now needs only deterministic processing
as an input. Idle extension is retained here for the exact group result. -/
theorem reconstruct
    (sub : OmitOutcome.FullSubspaces O)
    (base : ∀ N, 1 ≤ N → ∃ w : Apart.Weight (F N), (O N).states = Apart.base w)
    (ext : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      SwapCnot.Extends (M.states K) (linearMaps (M.changes K)))
    (paths : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K →
      QuantumLinks.PairPaths (M.states K) (M.changes K))
    (wire : ∀ K : V ≃ᵃ[ℝ] (Coord 2 → ℝ), Coordinates M K → Wiring M O K)
    (idle : SourceNode.A13 M.tables O) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  have mix := measurement_mixtures M O (faces_of_subspaces O sub) base ext paths wire
  apply Reconstruction.assemble O M sub ext paths
  intro K hk J ho hj
  have w := wire K hk J ho hj
  exact ⟨w.states,w.read,fun n hn => ⟨mix _ (Nat.one_le_pow _ _ (by decide)),w.before n hn⟩,
    w.pair,idle⟩

end RegisterProof
end
end FromAxioms.MeasurementMixtures
