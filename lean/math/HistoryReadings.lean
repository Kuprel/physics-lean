import math.InterferenceReadout
import math.LaboratorySpectra
import math.LaboratoryCluster
import math.ObserverReadings

/-!
# Laboratory histories from finite resolutions and two clocks

The resolution test uses raw matrix readings. Their composition laws
give a star algebra map. Compact frequency scans and repeatable energy
measurements recover positive time spectra in two independent directions.
-/
namespace Theory
noncomputable section
open Filter Topology MeasureTheory LaboratoryLimit LocalVacuum
  QubitFromModel QuantumTheory HistoryStatistics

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

/-- A matrix representation on a family of sets of admissible vectors. -/
structure Represented (ops : Family systems) (P : Panel systems A) : Prop where
  allowed : ∀ k, P.prepare k ∈ (ops (P.size k + 1)).states
  idle : ∀ k, P.read k 1 = 1
  succession : ∀ k a b, P.read k (a*b) = P.read k a * P.read k b
  superpose : ∀ k z a b, P.read k ((z:ℂ) • a + b) = z • P.read k a + P.read k b
  reverse : ∀ k a, P.read k (star a) = star (P.read k a)

/-- Every sequence of star algebra representations has the required
raw matrix identities. This also shows that no extra field is imposed
on an already represented sequence of samples. -/
def panel (S : Samples ops A) : Panel systems A where
  size := S.size
  prepare := S.prepare
  read k := S.eval k

theorem represented_panel (S : Samples ops A) : Represented ops (panel S) where
  allowed := S.allowed
  idle k := map_one (S.eval k)
  succession k a b := map_mul (S.eval k) a b
  superpose k z a b := by
    change S.eval k (z • a + b) = z • S.eval k a + S.eval k b
    rw [map_add, map_smul]
  reverse k a := map_star (S.eval k) a

/-- A generating set carrying a translation action and bounded supports. -/
structure Presentation (L : Lab A ι F) : Prop where
  span : Submodule.span ℂ (Set.range (word L)) = ⊤
  bounded : ∀ f, ∀ p ∈ L.support f, |p.1| + |p.2| ≤ L.radius f
  transport : ∀ t u f, L.support (L.shift t u f) = offset t u '' L.support f
  reset : ∀ i f, L.source i (L.shift 0 0 f) = L.source i f
  relabel : ∀ t u i f, L.move t u (L.source i f) = L.source i (L.shift t u f)

variable {P : Panel systems A} {L} (w : Presentation L)

def samples (r : Represented ops P) : Samples ops A where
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

/-- Equality on the generating symbols extends to every algebra element.
The action at the origin is therefore redundant as a separate law. -/
theorem Presentation.origin (h : Presentation L) (a : A) : L.move 0 0 a = a := by
  let fixed : Submodule ℂ A :=
    { carrier := {x | L.move 0 0 x = x}
      zero_mem' := map_zero _
      add_mem' := fun {x y} hx hy => (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
      smul_mem' := fun r x hx => (map_smul _ r x).trans (congrArg (r • ·) hx) }
  refine generation h fixed (map_one _) ?_ a
  intro i f x hx
  change L.move 0 0 x = x at hx
  change L.move 0 0 (L.source i f * x) = _
  rw [map_mul,h.relabel,h.reset,hx]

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

def histories (w : Presentation L) : Histories A ι F where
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

section WordLimits
variable [StarModule ℂ A] (S : ℕ → State A)

include w in
/-- A finite word is a single product of source symbols. It suffices
to measure errors and translation drift on these words. Every linear
combination then has a limit, with a locally cyclic vacuum whenever
both frequency scans pass the energy test. -/
theorem word_limit (error : List (ι × F) → ℕ → ℝ)
    (total : ∀ x, Summable (error x))
    (step : ∀ x n, dist ((S n).mean (word L x)) ((S (n+1)).mean (word L x)) ≤ error x n)
    (drift : ∀ t u x, Tendsto (fun n =>
      (S n).mean (L.move t u (word L x)) - (S n).mean (word L x)) atTop (𝓝 0)) :
    ∃ z : State A, (∀ a, Tendsto (fun n => (S n).mean a) atTop (𝓝 (z.mean a))) ∧
      (∀ x n, dist ((S n).mean (word L x)) (z.mean (word L x)) ≤ ∑' m, error x (n+m)) ∧
      (EnergyWindows (histories w) z →
        Translates z (histories w) ∧
        InteractingStatistics.cyclic (fun i => X z (histories w) i) (apart L) z.vacuum) := by
  have full : ∀ a, a ∈ Submodule.span ℂ (Set.range (word L)) := by rw [w.span]; simp
  obtain ⟨h,bound⟩ := State.summable_limit S (word L) full error total step
  refine ⟨State.pointwiseLimit S atTop h, State.tendsto_mean S atTop h, bound, fun K => ?_⟩
  have T : Translates (State.pointwiseLimit S atTop h) (histories w) := by
    apply K.translates
    intro t u
    apply (State.invariant_iff S atTop full h (L.move t u).toLinearMap).mpr
    rintro _ ⟨x, rfl⟩
    exact drift t u x
  exact ⟨T, cyclicity _ _ T⟩
end WordLimits

/-- It suffices to bound changes by a summable envelope. Conversely the
actual distances give the smallest nonnegative envelope. -/
theorem summable_steps_iff {α X : Type*} [PseudoMetricSpace X] (f : α → ℕ → X) :
    (∃ e : α → ℕ → ℝ, (∀ a, Summable (e a)) ∧
      ∀ a k, dist (f a k) (f a (k+1)) ≤ e a k) ↔
      ∀ a, Summable (fun k => dist (f a k) (f a (k+1))) := by
  constructor
  · rintro ⟨e,he,h⟩ a
    exact Summable.of_nonneg_of_le (fun _ => dist_nonneg) (h a) (he a)
  · intro h
    exact ⟨_,h,fun _ _ => le_rfl⟩

theorem cauchy_of_geometric {X : Type*} [PseudoMetricSpace X] {f : ℕ → X}
    {C r : ℝ} (hr : 0 ≤ r) (lt : r < 1)
    (step : ∀ k, dist (f k) (f (k+1)) ≤ C * r^k) : CauchySeq f :=
  cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ => dist_nonneg) step
    ((summable_geometric_of_lt_one hr lt).mul_left C))

/-- The original and translated descriptions use the same reference
in a binary interference measurement. -/
def shiftReadout (L : Lab A ι F) (mean : A → ℂ)
    (b : Bool) (x : (ℝ × ℝ × A) × Fin 3) : Bool → ℝ :=
  let z := mean (if b then L.move x.1.1 x.1.2.1 x.1.2.2 else x.1.2.2)
  InterferenceReadout.read z x.2

def shiftLimit (L : Lab A ι F) (read : A → ℕ → ℂ) :=
  shiftReadout L (fun a => limUnder atTop (read a))

theorem shift_range (L : Lab A ι F) (mean : A → ℂ) (b x i) :
    shiftReadout L mean b x i ∈ Set.Icc (0:ℝ) 1 :=
  InterferenceReadout.range _ _ _

theorem shift_total (L : Lab A ι F) (mean : A → ℂ) (b x) :
    ∑ i, shiftReadout L mean b x i = 1 :=
  InterferenceReadout.total _ _

theorem shift_iff {mean : A → ℂ} :
    (∀ b c x i, shiftReadout L mean b x i = shiftReadout L mean c x i) ↔
      ∀ t u a, mean (L.move t u a) = mean a := by
  constructor
  · intro same t u a
    exact InterferenceReadout.one_outcome fun r => same true false ((t,u,a),r) false
  · intro eq b c x i
    cases b <;> cases c <;> simp [shiftReadout,eq]

theorem same_limit_iff {f g : ℕ → ℂ}
    (hf : ∃ x, Tendsto f atTop (𝓝 x)) (hg : ∃ y, Tendsto g atTop (𝓝 y)) :
    limUnder atTop f = limUnder atTop g ↔
      Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  rw [hx.limUnder_eq,hy.limUnder_eq]
  constructor
  · rintro rfl
    simpa only [sub_self] using hx.sub hy
  exact fun h => sub_eq_zero.mp (tendsto_nhds_unique (hx.sub hy) h)

/-- Agreement of limiting probabilities is equivalent to vanishing
discrepancy of the complex means. This includes nonstationary finite stages. -/
theorem limit_iff {read : A → ℕ → ℂ}
    (conv : ∀ a, ∃ z, Tendsto (read a) atTop (𝓝 z)) :
    (∀ b c x i, shiftLimit L read b x i = shiftLimit L read c x i) ↔
    ∀ t u a, Tendsto (fun k => read (L.move t u a) k - read a k) atTop (𝓝 0) := by
  rw [shiftLimit,shift_iff]
  exact ⟨fun h t u a => (same_limit_iff (conv _) (conv _)).mp (h t u a),
    fun h t u a => (same_limit_iff (conv _) (conv _)).mpr (h t u a)⟩

/-- Exhaust the real line by finite frequency windows. -/
theorem band_limit {μ : Measure ℝ} {u f : ℝ → ℂ} (hi : Integrable u μ)
    (limit : ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ p in Set.Icc (-(k:ℝ)) k,
      u p * SpectralUniqueness.wave p t ∂μ) atTop (𝓝 (f t))) :
    ∀ t : ℝ, f t = ∫ p, u p * SpectralUniqueness.wave p t ∂μ := by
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

/-- A nonzero limit of integrals over nested sets forces integrability
on every member of the exhaustion. -/
theorem integrableOn_of_limit_ne_zero {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure X} {g : X → V}
    {B : ℕ → Set X} {z : V} (increasing : Monotone B)
    (limit : Tendsto (fun k => ∫ p in B k, g p ∂μ) atTop (𝓝 z)) (hz : z ≠ 0)
    (k : ℕ) : IntegrableOn g (B k) μ := by
  obtain ⟨n,hn,ne⟩ := ((eventually_ge_atTop k).and
    (limit.eventually (isOpen_ne.mem_nhds hz))).exists
  apply IntegrableOn.mono_set (t := B n) _ (increasing hn)
  by_contra h
  exact ne (integral_undef h)

/-- A nonzero limiting reading forces integrability on arbitrarily large
windows, since Lean assigns zero to an undefined integral. The first
absolute moment then controls the tails. -/
theorem integrable_of_band {μ : Measure ℝ} {u : ℝ → ℂ} {t : ℝ} {z : ℂ}
    (moment : Integrable (fun p => ‖u p‖ * |p|) μ)
    (limit : Tendsto (fun k : ℕ => ∫ p in Set.Icc (-(k:ℝ)) k,
      u p * SpectralUniqueness.wave p t ∂μ) atTop (𝓝 z)) (hz : z ≠ 0) :
    Integrable u μ := by
  let B := fun k : ℕ => Set.Icc (-(k:ℝ)) (k:ℝ)
  let w := fun p : ℝ => SpectralUniqueness.wave p t
  have cw : Continuous w := by unfold w SpectralUniqueness.wave; fun_prop
  have near (k : ℕ) : IntegrableOn u (B k) μ := by
    have mono : Monotone B := fun _ _ hn => Set.Icc_subset_Icc
      (neg_le_neg (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr hn)
    have h : Integrable (fun p => u p * w p) (μ.restrict (B k)) :=
      integrableOn_of_limit_ne_zero mono limit hz k
    have meas : AEStronglyMeasurable u (μ.restrict (B k)) := by
      apply (h.aestronglyMeasurable.mul cw.aestronglyMeasurable.inv₀).congr
      filter_upwards with p
      exact mul_inv_cancel_right₀ (Complex.exp_ne_zero _) _
    apply h.norm.mono' meas
    filter_upwards with p
    simp [w,SpectralUniqueness.wave,Complex.norm_exp]
  have cover : AECover μ atTop B :=
    aecover_Icc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have meas : AEStronglyMeasurable u μ :=
    cover.aestronglyMeasurable fun k => (near k).aestronglyMeasurable
  have far : IntegrableOn u (B 1)ᶜ μ := by
    apply moment.restrict.mono' meas.restrict
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl)] with p hp
    have hp' : 1 ≤ |p| := le_of_not_ge fun le => hp (by simpa [B] using abs_le.mp le)
    exact le_mul_of_one_le_right (norm_nonneg _) hp'
  simpa only [Set.union_compl_self,integrableOn_univ] using
    integrableOn_union.mpr ⟨near 1,far⟩

/-- There is an integrable spectral weight with the same observations.
For the identically zero signal one can take the zero weight. -/
theorem weight_of_bands {μ : Measure ℝ} {u f : ℝ → ℂ}
    (moment : Integrable (fun p => ‖u p‖ * |p|) μ)
    (limit : ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ p in Set.Icc (-(k:ℝ)) k,
      u p * SpectralUniqueness.wave p t ∂μ) atTop (𝓝 (f t))) :
    ∃ w : ℝ → ℂ, Integrable w μ ∧ Integrable (fun p => ‖w p‖ * |p|) μ ∧
      ∀ t : ℝ, f t = ∫ p, w p * SpectralUniqueness.wave p t ∂μ := by
  by_cases h : ∀ t, f t = 0
  · exact ⟨0,by simp,by simp,by simp [h]⟩
  obtain ⟨t,ht⟩ := not_forall.mp h
  have hi := integrable_of_band moment (limit t) ht
  exact ⟨u,hi,moment,band_limit hi limit⟩

end HistoryReadings
open HistoryReadings

namespace HistoryReadings
variable {J : Type*} {s : J → Set ℝ} {vac : ℝ} {prep : ℝ → ℕ → ℝ → Prop}
  {readings : Set ℝ}

variable [StarModule ℂ A]

section Bounded
variable {D : Type*} [CStarAlgebra D]

/-- For bounded history algebras of bounded energy the alternative construction requires
no summability test. The span of isometries follows from the unitary span. -/
theorem generated : LaboratoryCluster.generated D := by
  intro x
  have hx : x ∈ Submodule.span ℂ (unitary D : Set D) := by
    rw [CStarAlgebra.span_unitary]; trivial
  exact Submodule.span_mono (s := (unitary D : Set D)) (fun u hu => hu.1) hx
end Bounded
end HistoryReadings
end
end Theory
