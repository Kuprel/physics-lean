import math.MeasurementMixtures
import physics.Reconstruction

open Theory.OperationalProperties

namespace Theory.MeasurementMixtures
open Theory Matrix
open Theory.StateAutomorphisms Theory.KadisonWigner Theory.UnitaryActions
open Theory.StateEffects Theory.ModelOperations Theory.LevelFace
open Theory.StateCount Theory.ManyTables Theory.QuantumTheory
open Theory.ManyBits
open scoped ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

section Embeddings
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {L : Operations V} {R : Operations W} {C : W →ₗ[ℝ] Matrix β β ℂ}

/-- The part of A2 needed in a register. -/
abbrev Before (R : Operations W) : Prop := Axioms.A2 R

variable {D : V →ₗ[ℝ] Matrix α α ℂ} {e : α ↪ β} {j : V →ₗ[ℝ] W}

omit [DecidableEq α] in
theorem block_read (hr : Axioms.A3 R C) (e : α ↪ β) :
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

/-- A register needs just one fixed detector for the final readout.
Each effect chooses its own preceding unitary. -/
theorem realize_with (s : Slice L R C D e j) (hb : Before R)
    (hg : AllGates (densities β) (changes R C)) (r : Matrix β β ℂ → ℝ)
    (test : ∃ f ∈ R.effects, ∀ x ∈ R.states, f x = r (C x))
    {E : Matrix α α ℂ}
    (implements : ∃ U : Matrix β β ℂ, Uᴴ * U = 1 ∧ ∀ X, r (conjN U (padN e X)) = odds E X) :
    ∃ f ∈ L.effects, ∀ x ∈ L.states, f x = odds E (D x) := by
  obtain ⟨U,hu,heq⟩ := implements
  obtain ⟨_,⟨g,hg',act⟩,agree⟩ := hg _ hu
  obtain ⟨f,hf,read⟩ := test
  obtain ⟨a,ha,ra⟩ := s.restrictTest _ (hb g hg' f hf)
  refine ⟨a,ha,fun x hx => ?_⟩
  have hj := s.inside hx
  have hy : C (j x) ∈ densities β := by rw [s.chart x hx]; exact pad_mem _ (s.states.mapsTo hx)
  rw [← ra x hx,LinearMap.comp_apply,read _ (moves R hg' hj),← act _ hj,agree hy,
    s.chart x hx,heq]

/-- The smaller apparatus can implement any matrix effect with a single
unitary, an ordinary readout and restriction to the smaller system. -/
theorem realize (s : Slice L R C D e j)
    (hsize : 2 * Fintype.card α ≤ Fintype.card β)
    (hr : Axioms.A3 R C) (hb : Before R)
    (hg : AllGates (densities β) (changes R C))
    {E : Matrix α α ℂ} (he : Effect E) :
    ∃ f ∈ L.effects, ∀ x ∈ L.states, f x = odds E (D x) := by
  exact realize_with s hb hg (fun Y => (block e Y).trace.re)
    (block_read hr e) (dilate e hsize he)
end Embeddings

/-- Only OmissionFace and A17, at each one-outcome omission. The same embedding
must give the face and pull the tests back. -/
structure Omission {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : Operations V) (R : Operations W)
    (p : Module.Dual ℝ W) (j : V →ₗ[ℝ] W) : Prop where
  identify : Axioms.OmissionFace L R p j
  restrictTest : Axioms.A17 L R j

variable {F : ℕ → StateCount.System} (O : Family F)
def Faces : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (x : Fin (k+1) → (F (k+1)).Space) (p : Fin (k+1) → Module.Dual ℝ (F (k+1)).Space),
    (∀ i, x i ∈ (O (k+1)).states) → (∀ i, p i ∈ (O (k+1)).effects) →
    (∀ i j, p i (x j) = if i = j then 1 else 0) →
    (∀ y ∈ (O (k+1)).states, ∑ i, p i y = 1) →
    ∃ j, Omission (O k) (O (k+1)) (p 0) j

open Theory.OmitOutcome

/-- Individual diagonal entries suffice during the descent. -/
def Singles (m : ℕ) (C : (F m).Space →ₗ[ℝ] Matrix β β ℂ) : Prop :=
  ∀ i, ∃ f ∈ (O m).effects, ∀ x ∈ (O m).states, f x = (C x i i).re

omit [DecidableEq β] in
theorem singles {m : ℕ} {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ}
    (h : Axioms.A3 (O m) C) : Singles O m C := by
  classical
  intro i
  obtain ⟨f,hf,e⟩ := h (fun j => if j = i then 1 else 0) (by intro; split <;> simp)
  exact ⟨f,hf,fun x hx => by simp [e x hx]⟩

omit [Fintype β] in
theorem step (h : Faces O) {k m : ℕ} (hk : 1 ≤ k) (d : α ≃ Fin (k+1))
    {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ} (hr : Singles O m C)
    {D : (F (k+1)).Space →ₗ[ℝ] Matrix α α ℂ}
    {e : α ↪ β} {j : (F (k+1)).Space →ₗ[ℝ] (F m).Space}
    (s : Slice (O (k+1)) (O m) C D e j) :
    ∃ (D' : (F k).Space →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ) (e' : Fin k ↪ β) (j' : (F k).Space →ₗ[ℝ] (F m).Space),
      Slice (O k) (O m) C D' e' j' := by
  have hb (i : Fin (k+1)) : basisP (d.symm i) ∈ densities α := ketbra_mem (by simp)
  choose x hx ex using fun i => s.states.surjOn (hb i)
  have single (i : Fin (k+1)) : ∃ p ∈ (O (k+1)).effects,
      ∀ y ∈ (O (k+1)).states, p y = (D y (d.symm i) (d.symm i)).re := by
    obtain ⟨f,hf,hf'⟩ := hr (e (d.symm i))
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
    (hr : Singles O m C) (hs : Set.BijOn C (O m).states (densities β)) :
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

theorem charted (hf : Faces O) {N m : ℕ} (hn : 1 ≤ N)
    (w : Apart.Weight (F N)) (hw : (O N).states = Apart.base w)
    (hm : 2*N ≤ m) (d : β ≃ Fin m) {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ}
    (hr : Axioms.A3 (O m) C) (hb : Before (O m))
    (hs : Set.BijOn C (O m).states (densities β))
    (hg : AllGates (densities β) (changes (O m) C)) :
    Charted O N := by
  obtain ⟨D,e,j,s⟩ := descend O hf hn (show N < m by omega) d (singles O hr) hs
  have size : 2 * Fintype.card (Fin N) ≤ Fintype.card β := by
    rw [Fintype.card_congr d,Fintype.card_fin,Fintype.card_fin]
    exact hm
  exact chart_of_effects O w hw s.states fun _ => realize s size hr hb hg

/-- A fixed two-block test and the individual outcomes replace arbitrary
event grouping on the register. The smaller system may have any size
fitting into each of the two blocks. -/
theorem charted_by_detector {γ : Type} [Fintype γ] [DecidableEq γ] (hf : Faces O)
    {N m : ℕ} (hn : 1 ≤ N) (hm : N < m)
    (w : Apart.Weight (F N)) (hw : (O N).states = Apart.base w) (d : β ≃ Fin m)
    {C : (F m).Space →ₗ[ℝ] Matrix β β ℂ} (hr : Singles O m C) (hb : Before (O m))
    (hs : Set.BijOn C (O m).states (densities β)) (hg : AllGates (densities β) (changes (O m) C))
    (a b : γ ↪ β) (disjoint : (inclusion a)ᴴ * inclusion b = 0)
    (copy : Fin N ↪ γ)
    (test : ∃ f ∈ (O m).effects, ∀ x ∈ (O m).states, f x = (block a (C x)).trace.re) :
    Charted O N := by
  obtain ⟨D,e,j,s⟩ := descend O hf hn hm d hr hs
  exact chart_of_effects O w hw s.states fun _ h =>
    realize_with s hb hg (fun Y => (block a Y).trace.re) test (dilate_into e a b disjoint copy h)

section RegisterProof
open Theory.ThreeDimensions Theory.Turns Theory.TwoBits
open Theory.PairTables Theory.PairFromModel Theory.QubitFromModel
open Theory.PairGates Theory.PairWigner Theory.ManyBitPauli
open Theory.RegisterModel Theory.LocalExperiments
variable {T : Tables F} {b : Sites F}
  {D : Changes} {J : Chart} {O : Family F}

/-- Operational meaning of a register in the two calibrated port conventions.
The matrix encodes the readings linearly. It need not yet be positive. -/
structure Equipment (T : Tables F) (b : Sites F) (D : Changes) (J : Chart) (O : Family F) :
    Prop where
  states : ∀ n, 1 ≤ n → (O (size n)).states = preparations T b n
  read : ∀ n, 1 ≤ n → Axioms.A3 (O (size n)) (matrix T b n)
  before : ∀ n, 1 ≤ n → Axioms.A2 (O (size n))
  pair : IdlePlacement.PairAccess T O b D J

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
  obtain ⟨J,ho,hj,hd⟩ := OperationalRegisters.universal_chart M hk he hp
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
open Theory.BitCoords Theory.Symmetries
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
    ∀ N, 1 ≤ N → OperationalProperties.measurement_mixtures (O N) := by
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
    (idle : Axioms.AppendIdle M.tables O) :
    Module.finrank ℝ V = 3 ∧ ∀ N, 1 ≤ N → Reconstructed O N := by
  have mix := measurement_mixtures M O (faces_of_subspaces O sub) base ext paths wire
  apply Reconstruction.assemble O M sub ext paths
  intro K hk J ho hj
  have w := wire K hk J ho hj
  exact ⟨w.states,w.read,fun n hn => ⟨mix _ (Nat.one_le_pow _ _ (by decide)),w.before n hn⟩,
    w.pair,idle⟩
end RegisterProof
end
end Theory.MeasurementMixtures
