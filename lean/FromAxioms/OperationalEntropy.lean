import FromAxioms.QuantumConsequences
import FromAxioms.StrongSubadditivity
import FromAxioms.Entanglement
import FromAxioms.Thermal
import FromAxioms.AreaCapacity

/-!
# Information bounds for the original laboratory preparations

Bundle the hypotheses of Reconstruction.quantum_theory once. No coordinates
or density operators for the reconstructed systems are supplied. A choice of
labels on a complete measurement specifies a tensor factorization for the
entropy inequalities. The claims hold for every such choice.
-/
namespace FromAxioms.OperationalEntropy
open Matrix StateCount Laboratory Symmetries BitCoords PairTables Reconstruction
  QuantumTheory QuantumConsequences ModelOperations StateAutomorphisms
  Shannon Entanglement Composite Universal MeasureTheory StrongSubadditivity
open scoped ComplexOrder Kronecker
noncomputable section

structure Experiments (F : ℕ → System) (V G H : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] where
  T : Tomography F
  L : Labs T
  S : Set V
  ρ : G →* (V →L[ℝ] V)
  C : WeightedChart (F 2) S
  finite : FiniteShape S
  cont : ∀ v, Continuous fun g => ρ g v
  stable : ∀ g, ρ g '' S ⊆ S
  sector : V → V
  reach : SourceNode.A11 ρ S sector
  single : OneSector S sector
  lift : LiftPaths ρ
  D : Dynamics L
  approx : SourceNode.A12 (observed D 2)
  closed : TestLimits (observed D 2)
  cal : Calibrated T L C
  one : Single L C
  faces : ∀ m, 1 ≤ m → ProperFace (F m) (F (m+1))
  same : PairFaceIsBit C (pair L)
  action : PairAction C (pair L) H
  locality : LocalChanges C (pair L) finite.2 action ρ
  rules : Rules (counted L C finite (Reconstruction.chart_mix C) cont stable
    (paths_of_sector sector reach single lift) (exact_of_limits T L C D approx closed cal) one faces same action locality)
    (observed D)

variable {F : ℕ → System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] (E : Experiments F V G H)
  {N : ℕ} (hn : 1 ≤ N)
local notation "M" => Matrix (Fin N) (Fin N) ℂ
local notation "O" => observed E.D N

include hn in
theorem coordinates : Reconstructed (observed E.D) N :=
  (Reconstruction.quantum_theory E.T E.L E.C E.finite E.cont E.stable
    E.sector E.reach E.single E.lift E.D E.approx E.closed E.cal
    E.one E.faces E.same E.action E.locality E.rules.subspace
    E.rules.extend E.rules.paths E.rules.wire E.rules.idle).2 N hn

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

def label (e : A ≃ Fin N) (X : M) := X.submatrix e e

omit [DecidableEq A] in
theorem labeled {X : M} (h : X ∈ densities (Fin N)) (e : A ≃ Fin N) :
    label e X ∈ densities A :=
  ⟨h.1.submatrix e, (trace_relabel e X).trans h.2⟩

include hn in
omit [DecidableEq A] in
theorem prepare (e : A ≃ Fin N) {Y : Matrix A A ℂ} (hy : Y ∈ densities A) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      ∃ x ∈ (O).states, label e (L x) = Y := by
  obtain ⟨L,h⟩ := coordinates E hn
  have hm : Y.submatrix e.symm e.symm ∈ densities (Fin N) :=
    ⟨hy.1.submatrix _,(trace_relabel e.symm Y).trans hy.2⟩
  obtain ⟨x,hx,hX⟩ := h.states.surjOn hm
  exact ⟨L,h,x,hx,by simp [label,hX,submatrix_submatrix]⟩

variable (x : (F N).Space) (hx : x ∈ (observed E.D N).states)
include hn hx

theorem purify :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      ∃ ψ : Fin N × Fin N → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ptraceB (ketbra ψ ψ) = L x := by
  obtain ⟨L,h⟩ := coordinates E hn
  have s := h.states.mapsTo hx
  exact ⟨L,h,purification s.1 s.2⟩

theorem subadditive (e : A × B ≃ Fin N) {k : ℝ} (hk : 0 < k) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      let Y := label e (L x)
      vonNeumann k Y ≤ vonNeumann k (ptraceB Y) + vonNeumann k (ptraceA Y) ∧
      (vonNeumann k Y = vonNeumann k (ptraceB Y) + vonNeumann k (ptraceA Y) ↔
        Y = ptraceB Y ⊗ₖ ptraceA Y) := by
  obtain ⟨L,h⟩ := coordinates E hn
  have s := labeled (h.states.mapsTo hx) e
  exact ⟨L,h,vonNeumann_subadd k hk s.1 s.2,vonNeumann_subadd_eq_iff k hk s.1 s.2⟩

theorem triangle (e : A × B ≃ Fin N) {k : ℝ} (hk : 0 < k) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      let Y := label e (L x)
      |vonNeumann k (ptraceB Y) - vonNeumann k (ptraceA Y)| ≤ vonNeumann k Y := by
  obtain ⟨L,h⟩ := coordinates E hn
  have s := labeled (h.states.mapsTo hx) e
  exact ⟨L,h,araki_lieb k hk s.1 s.2⟩

theorem strong (e : A × B × C ≃ Fin N) {k : ℝ} (hk : 0 ≤ k) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      let Y := label e (L x)
      vonNeumann k Y + vonNeumann k (ptraceB (ptraceA Y)) ≤
        vonNeumann k (discardC Y) + vonNeumann k (ptraceA Y) := by
  obtain ⟨L,h⟩ := coordinates E hn
  exact ⟨L,h,strong_subadditivity k hk (labeled (h.states.mapsTo hx) e).1⟩

theorem conditional (e : A × B ≃ Fin N) (k : ℝ) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      let Y := label e (L x)
      ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
        vonNeumann k (ptraceA Y) - vonNeumann k Y = k * ∫ t in (0 : ℝ)..1, f t ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsGreatest (Set.range
          (quadraticTest Y ((1 : Matrix A A ℂ) ⊗ₖ ptraceA Y) t)) (t * f t) := by
  obtain ⟨L,h⟩ := coordinates E hn
  exact ⟨L,h,conditional_entropy_variational k (labeled (h.states.mapsTo hx) e).1⟩

/-- The Tsirelson bound for every preparation, in any chosen product labeling. -/
theorem chsh (e : A × B ≃ Fin N) (a b : Matrix A A ℂ) (u v : Matrix B B ℂ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (hu : u.IsHermitian) (hv : v.IsHermitian)
    (a2 : a*a = 1) (b2 : b*b = 1) (u2 : u*u = 1) (v2 : v*v = 1) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
      |((label e (L x) * (a ⊗ₖ u + a ⊗ₖ v + b ⊗ₖ u - b ⊗ₖ v)).trace).re| ≤ 2 * √2 := by
  obtain ⟨L,h⟩ := coordinates E hn
  have s := labeled (h.states.mapsTo hx) e
  exact ⟨L,h,(Locc.tsirelson_state s.1 s.2 a b u v ha hb hu hv a2 b2 u2 v2).1⟩

/- Every normalized pure vector can be prepared. The two reduced entropies agree. -/
omit hx in
theorem pure (e : A × B ≃ Fin N) (ψ : A × B → ℂ) (unit : star ψ ⬝ᵥ ψ = 1) (k : ℝ) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧ ∃ y ∈ (O).states,
      label e (L y) = ketbra ψ ψ ∧
      vonNeumann k (ptraceB (label e (L y))) = vonNeumann k (ptraceA (label e (L y))) := by
  have hs : ketbra ψ ψ ∈ densities (A × B) :=
    ⟨ketbra_posSemidef ψ, (ketbra_trace ψ ψ).trans unit⟩
  obtain ⟨L,h,y,hy,eq⟩ := prepare E hn e hs
  exact ⟨L,h,y,hy,eq,by rw [eq]; exact pure_reduced_entropy k ψ⟩

/- A complete list of effects gives actual tests and a normalized distribution. -/
open StateEffects in
theorem readout {W : ℕ} (P : Fin W → M) (hP : ∀ i, Effect (P i))
    (total : ∑ i, P i = 1) {k : ℝ} (hk : 0 < k) :
    ∃ L : (F N).Space →ₗ[ℝ] M, Identifies O L ∧
    ∃ f : Fin W → Module.Dual ℝ (F N).Space, (∀ i, f i ∈ (O).effects) ∧
      (∀ i y, y ∈ (O).states → f i y = (L y * P i).trace.re) ∧
      (∀ i, 0 ≤ f i x) ∧ ∑ i, f i x = 1 ∧
      shannon k (fun i => f i x) ≤ k * Real.log W := by
  obtain ⟨L,h⟩ := coordinates E hn
  choose f hf he using fun i => h.test _ (hP i)
  have eq : ∀ i y, y ∈ (O).states → f i y = (L y * P i).trace.re := by
    intro i y hy
    rw [he i y hy, trace_mul_comm]
    rfl
  have s := h.states.mapsTo hx
  have p := measurement_odds (L x) s.1 s.2 P (fun i => (hP i).1) total
  have pos : ∀ i, 0 ≤ f i x := fun i => (eq i x hx).symm ▸ p.1 i
  have one : ∑ i, f i x = 1 := by simp_rw [fun i => eq i x hx]; exact p.2
  exact ⟨L,h,f,hf,eq,pos,one,by simpa using shannon_le_log k (fun i => f i x) hk pos one⟩

omit hx in
/-- Arbitrary readable preparations, with no purity or orthogonality assumption. -/
theorem capacity {W : ℕ} (a : Fin W → (F N).Space) (ha : ∀ i, a i ∈ (O).states)
    (f : Fin W → Module.Dual ℝ (F N).Space) (hf : ∀ i, f i ∈ (O).effects)
    (yes : ∀ i, f i (a i) = 1) (no : ∀ i j, i ≠ j → f j (a i) = 0) :
    W ≤ N := by
  obtain ⟨L,h⟩ := coordinates E hn
  choose P hp he using fun i => h.effect _ (hf i)
  have state := fun i => (h.states.mapsTo (ha i)).1
  have val (i j : Fin W) : (L (a i) * P j).trace = (f j (a i) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, he j _ (ha i), trace_mul_comm]
      rfl
    · exact (Capacity.trace_mul_posSemidef_nonneg _ _ (state i) (hp j).1).2
  exact Capacity.capacity_le_mixed (fun i => L (a i)) P state (fun i => (hp i).1)
    (fun i => by rw [val,yes,Complex.ofReal_one])
    (fun i j hij => by rw [val,no i j hij,Complex.ofReal_zero])

omit hx in
theorem count {W : ℕ} (hw : 0 < W) (a : Fin W → (F N).Space) (ha : ∀ i, a i ∈ (O).states)
    (f : Fin W → Module.Dual ℝ (F N).Space) (hf : ∀ i, f i ∈ (O).effects)
    (yes : ∀ i, f i (a i) = 1) (no : ∀ i j, i ≠ j → f j (a i) = 0)
    {b : ℝ} (cost : shannon 1 (fun j => ∑ i, 1 / (W : ℝ) * f j (a i)) ≤ b) :
    W ≤ N ∧ (W : ℝ) ≤ Real.exp b := by
  have eq := AreaCapacity.perfect_readout hw (fun i j => f j (a i)) yes no
  exact ⟨capacity E hn a ha f hf yes no, AreaCapacity.count_of_entropy_le (eq ▸ cost)⟩

omit hx in
open StateEffects Thermal in
theorem gibbs_bound {W : ℕ} [NeZero W] (P : Fin W → M) (hP : ∀ i, Effect (P i))
    (total : ∑ i, P i = 1) (a : (F N).Space) (ha : a ∈ (O).states)
    (energy : Fin W → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T) :
    ∃ f : Fin W → Module.Dual ℝ (F N).Space, (∀ i, f i ∈ (O).effects) ∧
      (∑ i, f i a) = 1 ∧
      let p := fun i => f i a
      meanEnergy energy p = meanEnergy energy (gibbs energy k T) →
        shannon k p ≤ shannon k (gibbs energy k T) ∧
        (shannon k p = shannon k (gibbs energy k T) ↔ p = gibbs energy k T) := by
  obtain ⟨_,_,f,hf,_,pos,one,_⟩ := readout E hn a ha P hP total hk
  exact ⟨f,hf,one,gibbs_max_entropy energy (fun i => f i a) hk ht pos one⟩

end
end FromAxioms.OperationalEntropy
