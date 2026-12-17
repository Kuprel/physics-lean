import FromAxioms.LaboratorySpectra
import FromAxioms.LaboratoryCluster
import FromAxioms.ObserverReadings

/-!
# Laboratory histories from finite resolutions and two clocks

The resolution test uses raw matrix readings. Their composition laws
give a star algebra map. Compact frequency scans and repeatable energy
measurements recover positive time spectra in two independent directions.
-/
namespace FromAxioms
noncomputable section
open Filter Topology MeasureTheory SourceNode LaboratoryLimit LocalVacuum
  QubitFromModel QuantumConsequences QuantumTheory HistoryStatistics

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [AddCommGroup F] [Module ℂ F]
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S systems H} {ops : Family systems}

namespace HistoryReadings

structure Panel (systems : ℕ → StateCount.System) (A : Type*) where
  size : ℕ → ℕ
  prepare : ∀ k, (systems (size k + 1)).Space
  read : ∀ k, A → Matrix (Fin (size k + 1)) (Fin (size k + 1)) ℂ

/-- Source symbols and relabelings of the formal history algebra.
The coordinates describe the time and longitudinal position of a pulse. -/
structure Lab (A ι F : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [AddCommGroup F] [Module ℂ F] where
  source : ι → F →ₗ[ℂ] A
  support : F → Set (ℝ × ℝ)
  radius : F → ℝ
  shift : ℝ → ℝ → F → F
  move : ℝ → ℝ → A →⋆ₐ[ℂ] A

variable (L : Lab A ι F)

def word (w : List (ι × F)) : A := (w.map fun p => L.source p.1 p.2).prod

def apart (f g : F) : Prop :=
  ∀ p ∈ L.support f, ∀ q ∈ L.support g, |p.1-q.1| < |p.2-q.2|

def offset (t u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1+2*(t+u),p.2+(t-u))

end HistoryReadings
open HistoryReadings

structure SourceNode.A19.resolutions (ops : Family systems) (P : Panel systems A) : Prop where
  allowed : ∀ k, P.prepare k ∈ (ops (P.size k + 1)).states
  idle : ∀ k, P.read k 1 = 1
  succession : ∀ k a b, P.read k (a*b) = P.read k a * P.read k b
  superpose : ∀ k z a b, P.read k ((z:ℂ) • a + b) = z • P.read k a + P.read k b
  reverse : ∀ k a, P.read k (star a) = star (P.read k a)

structure SourceNode.A19.historyWords (L : Lab A ι F) : Prop where
  span : Submodule.span ℂ (Set.range (word L)) = ⊤
  bounded : ∀ f, ∀ p ∈ L.support f, |p.1| + |p.2| ≤ L.radius f
  transport : ∀ t u f, L.support (L.shift t u f) = offset t u '' L.support f
  origin : ∀ a, L.move 0 0 a = a
  relabel : ∀ t u i f, L.move t u (L.source i f) = L.source i (L.shift t u f)

variable (rules : Rules M ops) {P : Panel systems A}
  {L : Lab A ι F} (r : A19.resolutions ops P) (w : A19.historyWords L)

namespace HistoryReadings

def samples (r : A19.resolutions ops P) : Samples ops A where
  size := P.size
  prepare := P.prepare
  allowed := r.allowed
  eval k :=
    have add (a b) : P.read k (a+b) = P.read k a + P.read k b := by
      simpa using r.superpose k 1 a b
    have zero : P.read k 0 = 0 := by
      have h := add 0 0
      rw [zero_add] at h
      exact add_left_cancel (by simpa using h.symm : P.read k 0 + P.read k 0 = P.read k 0 + 0)
    { toFun := P.read k
      map_zero' := zero
      map_one' := r.idle k
      map_add' := add
      map_mul' := r.succession k
      commutes' := fun z => by
        simpa [Algebra.algebraMap_eq_smul_one,zero,r.idle] using r.superpose k z 1 0
      map_star' := r.reverse k }

include w in
theorem generation (N : Submodule ℂ A) (one : 1 ∈ N)
    (step : ∀ i f a, a ∈ N → L.source i f * a ∈ N) (a : A) : a ∈ N := by
  have h : Submodule.span ℂ (Set.range (word L)) ≤ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨xs,rfl⟩
    change word L xs ∈ N
    induction xs with
    | nil => simpa [word] using one
    | cons i l ih => simpa [word] using step i.1 i.2 _ ih
  exact h (by rw [w.span]; trivial)

include w in
theorem distant (f g : F) (t u : ℝ) (h : L.radius f + L.radius g < gap t u) :
    apart L f (L.shift t u g) := by
  intro p hp q hq
  rw [w.transport] at hq
  obtain ⟨x,hx,rfl⟩ := hq
  simp only [gap,offset] at *
  have a := w.bounded f p hp
  have b := w.bounded g x hx
  have d := neg_le_abs (p.2 - (x.2 + (t-u)))
  rw [abs_lt]
  constructor <;> linarith [le_abs_self p.1,neg_le_abs p.1,le_abs_self x.1,
    neg_le_abs x.1,le_abs_self p.2,neg_le_abs x.2,le_abs_self (t+u),neg_le_abs (t+u)]

def histories (w : A19.historyWords L) : Histories A ι F where
  source := L.source
  generate := generation w
  sep := apart L
  symm := by
    intro f g h q hq p hp
    simpa only [abs_sub_comm q.1 p.1,abs_sub_comm q.2 p.2] using h p hp q hq
  extent := L.radius
  shift := L.shift
  preserves := by
    intro t u f g h p hp q hq
    rw [w.transport] at hp hq
    obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,hy,rfl⟩ := hq
    simpa [offset] using h x hx y hy
  apart := distant w
  move := L.move
  origin := w.origin
  translate := w.relabel

end HistoryReadings

def SourceNode.A19.refinement (rules : Rules M ops) (r : A19.resolutions ops P) : Prop :=
  ∃ e : A → ℕ → ℝ, (∀ a, Summable (e a)) ∧ ∀ a k,
    dist (average rules (samples r) a k) (average rules (samples r) a (k+1)) ≤ e a k

def SourceNode.A19.shiftComparison (rules : Rules M ops) (r : A19.resolutions ops P)
    (L : Lab A ι F) : Prop :=
  ∀ t u a, Tendsto (fun k => dist (average rules (samples r) (L.move t u a) k)
    (average rules (samples r) a k)) atTop (𝓝 0)

/-- Finite bandwidths in the two-clock experiment. The windows enter the
repeatability test individually, without assuming a sign for the result. -/
def SourceNode.A19.clockScan (samples : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (μ : Measure ℝ) (w : ℝ → ℂ), IsFiniteMeasureOnCompacts μ ∧
    Integrable w μ ∧ Integrable (fun p => ‖w p‖ * |p|) μ ∧
    (∀ K : Set ℝ, IsCompact K → (∫ p in K, p ∂μ) ∈ samples) ∧
    ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ p in Set.Icc (-(k:ℝ)) k,
      w p * SpectralUniqueness.wave p t ∂μ) atTop (𝓝 (f t))

namespace HistoryReadings
variable {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ℝ → ℕ → ℝ → Prop}
  {readings : Set ℝ} (a22 : A22 s) (copies : A22.repeatable s vac readings prep)

theorem convergent_laboratory_data (h : A19.refinement rules r) :
    converges rules (samples r) ∧ ∀ k, matrix rules (samples r) k ∈
      StateAutomorphisms.densities (Fin (P.size k+1)) := by
  obtain ⟨e,total,step⟩ := h
  exact ⟨LaboratorySpectra.convergent rules (samples r) e total step,physical rules (samples r)⟩

theorem uniform (shifts : A19.shiftComparison rules r L) :
    LaboratoryCluster.uniform rules (samples r) (histories w) := by
  intro t u a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [dist_eq_norm] using! shifts t u a

include a22 copies in
theorem resolution {f : ℝ → ℂ} (scan : A19.clockScan readings f) : resolved f := by
  obtain ⟨μ,u,fin,hi,hp,windows,limit⟩ := scan
  refine ⟨μ,u,fin,hi,hp,fun K hk => ObserverReadings.nonnegative a22 copies _ (windows K hk),?_⟩
  intro t
  let B := fun k : ℕ => Set.Icc (-(k:ℝ)) (k:ℝ)
  have mono : Monotone B := fun _ _ h =>
    Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have all : (⋃ k, B k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨k,h⟩ := exists_nat_gt |p|
    exact Set.mem_iUnion.mpr ⟨k,by simpa [B,abs_le] using (abs_le.mp h.le)⟩
  have integrable : Integrable (fun p => u p * SpectralUniqueness.wave p t) μ := by
    have c : Continuous (fun p => SpectralUniqueness.wave p t) := by
      unfold SpectralUniqueness.wave; fun_prop
    refine hi.norm.mono' (hi.aestronglyMeasurable.mul c.aestronglyMeasurable) ?_
    filter_upwards with p
    simp [SpectralUniqueness.wave,Complex.norm_exp]
  have l := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) mono
    (integrable.integrableOn (s := ⋃ k, B k))
  rw [all,setIntegral_univ] at l
  exact tendsto_nhds_unique (limit t) l

variable [StarModule ℂ A]

structure Clocks (L : Lab A ι F) (readings : Set ℝ) (z : State A) : Prop where
  first : ∀ (v : z.model.F) a u, A19.clockScan readings
    (fun t => inner ℂ v (z.model.j (L.move t u a)))
  second : ∀ (v : z.model.F) a t, A19.clockScan readings
    (fun u => inner ℂ v (z.model.j (L.move t u a)))

include a22 copies in
theorem history_translation_spectra (shifts : A19.shiftComparison rules r L)
    (conv : converges rules (samples r))
    (clocks : Clocks L readings (LaboratoryLimit.limit rules (samples r) conv)) :
    Frames rules (samples r) conv (histories w) :=
  ⟨uniform rules r w shifts,fun v a u => resolution a22 copies (clocks.first v a u),
    fun v a t => resolution a22 copies (clocks.second v a t)⟩

include a22 copies in
/-- The state is the specified limit of the finite readings. This form
allows later experiments on that same state, with no choice of vacuum. -/
theorem reconstruct (h : A19.refinement rules r) (shifts : A19.shiftComparison rules r L)
    (clocks : Clocks L readings (LaboratoryLimit.limit rules (samples r)
      (convergent_laboratory_data rules r h).1)) :
    let z := LaboratoryLimit.limit rules (samples r) (convergent_laboratory_data rules r h).1
    Translates z (histories w) ∧
      InteractingStatistics.cyclic (fun i => X z (histories w) i) (apart L) z.vacuum := by
  let conv := (convergent_laboratory_data rules r h).1
  have T := translates rules (samples r) conv (histories w)
    (history_translation_spectra rules r w a22 copies shifts conv clocks)
  exact ⟨T,cyclicity _ _ T⟩

include a22 copies in
theorem vacuum (h : A19.refinement rules r) (shifts : A19.shiftComparison rules r L)
    (clocks : ∀ conv, Clocks L readings (LaboratoryLimit.limit rules (samples r) conv)) :
    ∃ z : State A, (∀ a, Tendsto (average rules (samples r) a) atTop (𝓝 (z.mean a))) ∧
      Translates z (histories w) ∧
      InteractingStatistics.cyclic (fun i => X z (histories w) i) (apart L) z.vacuum := by
  have conv := (convergent_laboratory_data rules r h).1
  let z := LaboratoryLimit.limit rules (samples r) conv
  exact ⟨z,moments rules (samples r) conv,
    reconstruct rules r w a22 copies h shifts (clocks conv)⟩

section Bounded
variable {D : Type*} [CStarAlgebra D]

/-- For bounded history algebras the alternative construction requires
no summability test. The span of isometries follows from the unitary span. -/
theorem generated : LaboratoryCluster.generated D := by
  intro x
  have hx : x ∈ Submodule.span ℂ (unitary D : Set D) := by
    rw [CStarAlgebra.span_unitary]; trivial
  exact Submodule.span_mono (fun u hu => hu.1) hx

include a22 copies in
theorem cluster {Q : Panel systems D} {B : Lab D ι F}
    (q : A19.resolutions ops Q) (b : A19.historyWords B)
    (shifts : A19.shiftComparison rules q B)
    (clocks : ∀ z, LaboratoryCluster.approximable rules (samples q) z → Clocks B readings z) :
    ∃ z : State D, LaboratoryCluster.approximable rules (samples q) z ∧
      Translates z (histories b) := by
  obtain ⟨z,hz⟩ := LaboratoryCluster.experiments generated rules (samples q)
  have h := clocks z hz
  exact ⟨z,hz,LaboratoryCluster.stationary rules (samples q) (histories b) z hz
    (uniform rules q b shifts), fun v a u =>
    energy_floor (resolution a22 copies (h.first v a u)),fun v a t =>
    energy_floor (resolution a22 copies (h.second v a t))⟩

end Bounded
end HistoryReadings
end
end FromAxioms
