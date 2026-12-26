import CheckPhases
import math.WilsonTube
import math.WilsonBoundary

/-!
# Euclidean decay implies a Hamiltonian gap

Only two successive blocks of equal length need to be separated.
A common decay rate for every such point correlation suffices. The limiting
constant and the prefactor need not be controlled as the configuration
changes. The argument filters the analytic continuation at strictly ordered
heights before taking a tempered distributional boundary.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

open Hierarchy WilsonTube

/-- Step profile used to translate the right block of a product. -/
def stepTime (k : ℕ) {n : ℕ} (i : Fin n) : ℝ := if i.val < k then 0 else 1

theorem step_mono (k n : ℕ) : Monotone (stepTime k (n := n)) := by
  intro i j hij
  have a : i.val ≤ j.val := hij
  unfold stepTime
  split_ifs <;> norm_num
  omega

def velocities {n : ℕ} (v : Fin n → ℝ) : Points n :=
  WithLp.toLp 2 fun i => WilsonTime.along (v i)

theorem along_add (x : Spacetime) (s : ℝ) :
    time (x + WilsonTime.along s) = time x + s ∧ spatial (x + WilsonTime.along s) = spatial x := by
  constructor
  · simp [time,WilsonTime.along,timeAxis]
  · ext i
    change (x + WilsonTime.along s) i.castSucc = x i.castSucc
    simp only [PiLp.add_apply,WilsonTime.along,PiLp.single_apply,
      ite_eq_right (Fin.castSucc_ne_last i),add_zero]

theorem along_scale (s t : ℝ) : t • WilsonTime.along s = WilsonTime.along (t*s) := by
  ext i
  by_cases h : i = Fin.last 3 <;> simp [WilsonTime.along,h]

/-- Change only the time coordinates of an existing configuration. -/
def withTimes {n : ℕ} (x : Points n) (y : Fin n → ℝ) : Points n :=
  WithLp.toLp 2 fun i => x i + WilsonTime.along (y i - time (x i))

theorem time_set {n : ℕ} (x : Points n) (y : Fin n → ℝ) (i : Fin n) :
    time (withTimes x y i) = y i := by
  change time (x i + WilsonTime.along _) = _
  rw [(along_add _ _).1,add_sub_cancel]

theorem space_set {n : ℕ} (x : Points n) (y : Fin n → ℝ) :
    spatialPoints (withTimes x y) = spatialPoints x := funext fun i => (along_add (x i) _).2

section
open Hierarchy WilsonTube

variable {n : ℕ}

theorem shifted_space (x : Points n) (v : Fin n → ℝ) (t : ℝ) :
    spatialPoints (x + t • velocities v) = spatialPoints x := by
  funext i
  change spatial (x i + t • WilsonTime.along (v i)) = spatial (x i)
  rw [along_scale,(along_add _ _).2]

theorem shifted_time (x : Points n) (v : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    time ((x + t • velocities v) i) = time (x i) + t * v i := by
  change time (x i + t • WilsonTime.along (v i)) = _
  rw [along_scale,(along_add _ _).1]

theorem shifted_tube (r : ℝ) (hr : 0 < r) (y : Fin n → ℝ) (hy : StrictMono y) (x : Points n) :
    complexShift r y x ∈ orderedTube n := by
  intro i j hij
  simpa [complexShift] using mul_lt_mul_of_pos_left (hy hij) hr

theorem slice_coordinates (r : ℝ) (y : Fin n → ℝ) :
    Continuous (fun x : Points n => (complexShift r y x,spatialPoints x)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · unfold complexShift time
    fun_prop
  · unfold spatialPoints spatial
    exact (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
      (continuous_pi fun j => by fun_prop)

theorem pure_configuration (y : Fin n → ℝ) (z : Fin n → Space) :
    ∃ x : Points n, spatialPoints x = z ∧ ∀ i, time (x i) = y i := by
  refine ⟨WithLp.toLp 2 fun i => WithLp.toLp 2 (Fin.snoc (z i).ofLp (y i)),?_,?_⟩
  · ext i j
    simp [spatialPoints,spatial]
  · intro i
    simp only [time,timeAxis,Fin.snoc_last]

end

open Hierarchy WilsonTube
open scoped SchwartzMap FourierTransform

def sliceWave (T : Hierarchy C) {n : ℕ} (v : Fin n → T.Tag)
    (y : Fin n → ℝ) (r : ℝ) (x : Points n) : ℂ :=
  T.continuation v (complexShift r y x) (spatialPoints x)

/-- Analytic regularity used in addition to the October interface.
The November reconstruction supplies these properties in every sector. -/
structure TemperedTube (T : Hierarchy C) : Prop where
  fixed (x : Spacetime) (a : T.labels.carrier) :
    T.theory.poincare.onLabels (T.theory.poincare.pureTranslation x) a = a
  joint {n : ℕ} (v : Fin n → T.Tag) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation v p.1 p.2)
      (orderedTube n ×ˢ univ)
  bounded {n : ℕ} (v : Fin n → T.Tag) (δ : ℝ) (hd : δ ∈ Ioc 0 1) :
    ∃ A : ℝ, ∀ (u : Fin n → Space) (z : Fin n → ℂ),
      spaced δ (fun i => (z i).im) → ‖T.continuation v z u‖ ≤ A
  boundary {n : ℕ} (v : Fin n → T.Tag) (y : Fin n → ℝ) (hy : StrictMono y)
      (f : 𝓢(Points n,ℂ)) : ∃ a : ℂ,
    Tendsto (fun r => ∫ x, sliceWave T v y r x * f x) (𝓝[>] 0) (𝓝 a)
  products {n : ℕ} (tests : Fin n → YangMills.TestFunction) :
    ∃ f : 𝓢(Points n,ℂ), ∀ x, f x = tensorTest tests x

/-- Shift the right half of an ordered configuration in Euclidean time.
Only the exponential rate is common. The constant need not be specified. -/
def Cluster (T : Hierarchy C) (m : ℝ) : Prop :=
  ∀ (n k : ℕ), n = k+k → ∀ (v : Fin n → T.Tag) (x : Points n),
    StrictMono (fun i => time (x i)) → ∃ c : ℂ, ∃ D : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖T.correlation (some T.selected) v (x + s • velocities (stepTime k)) - c‖ ≤
        D * Real.exp (-m*s)

section
open Hierarchy WilsonTube
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {m : ℝ}

theorem strict_separated {x : Points n} (hx : StrictMono fun i => time (x i)) :
    x ∈ WilsonFamily.separated n := fun _ _ h => hx.injective (congrArg time h)

theorem strict_shift {y v : Fin n → ℝ} (hy : StrictMono y) (hv : Monotone v)
    {s : ℝ} (hs : 0 ≤ s) : StrictMono fun i => y i + s*v i :=
  fun _ _ hij => add_lt_add_of_lt_of_le (hy hij) (mul_le_mul_of_nonneg_left (hv hij.le) hs)

theorem tube_decay (h : T.Reconstructed) (c : Cluster T m)
    {k : ℕ} (hk : n = k+k) (v : Fin n → T.Tag) (u : Fin n → Space) :
    WilsonTube.EuclideanDecay (fun z => T.continuation v z u) (stepTime k) m := by
  intro y hy
  obtain ⟨x,hx,e⟩ := pure_configuration y u
  obtain ⟨a,D,r⟩ := c _ _ hk v x (by simp_rw [e]; exact hy)
  refine ⟨a,D,fun s hs => ?_⟩
  specialize r s hs
  let z := x + s • velocities (stepTime k)
  have b (i : Fin n) : time (z i) = y i + s * stepTime k i := by
    unfold z
    rw [shifted_time,e]
  have j : StrictMono fun i => time (z i) := by
    simp_rw [b]
    exact strict_shift hy (step_mono k n) hs
  rw [← h.root v z j,shifted_space,hx] at r
  have f : imaginaryTimes z = fun i => ((y i + s*stepTime k i : ℝ):ℂ)*Complex.I := by
    funext i
    change (time (z i):ℂ) * Complex.I = _
    rw [b]
  rw [f] at r
  exact r

end

section
open Hierarchy WilsonTube
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {m : ℝ}

theorem slice_continuous (a : TemperedTube T) (v : Fin n → T.Tag)
    (y : Fin n → ℝ) (hy : StrictMono y) (r : ℝ) (hr : 0 < r) :
    Continuous (sliceWave T v y r) :=
  (a.joint v).comp_continuous (slice_coordinates r y) fun x =>
    ⟨shifted_tube r hr y hy x,mem_univ _⟩

theorem slice_bounded (a : TemperedTube T) (v : Fin n → T.Tag)
    (y : Fin n → ℝ) (hy : StrictMono y) (r : ℝ) (hr : 0 < r) :
    ∃ A : ℝ, ∀ x, ‖sliceWave T v y r x‖ ≤ A := by
  have j : StrictMono fun i => r*y i := fun _ _ h => mul_lt_mul_of_pos_left (hy h) hr
  obtain ⟨δ,b,R,p,q⟩ := near_order 0 _ j
  obtain ⟨A,u⟩ := a.bounded v δ b
  refine ⟨A,fun x => u _ _ ?_⟩
  simpa [complexShift] using q 0 (by simpa using p)

theorem slice_filter (h : T.Reconstructed) (a : TemperedTube T)
    (c : Cluster T m) (hm : 0 < m) {k : ℕ} (hk : n = k+k)
    {ψ : 𝓢(ℝ,ℂ)} (p : WilsonFrequency.InWindow m ψ)
    (v : Fin n → T.Tag) (y : Fin n → ℝ) (hy : StrictMono y)
    (r : ℝ) (hr : 0 < r) (x : Points n) :
    (∫ t : ℝ, 𝓕 ψ t * sliceWave T v y r (x + t • velocities (stepTime k))) = 0 := by
  have b : BoundedSlices (fun z => T.continuation v z (spatialPoints x)) := by
    intro δ hd
    obtain ⟨A,u⟩ := a.bounded v δ hd
    exact ⟨A,u (spatialPoints x)⟩
  have j : StrictMono fun i => r*y i := fun _ _ s => mul_lt_mul_of_pos_left (hy s) hr
  have e (t : ℝ) : complexShift r y (x + t • velocities (stepTime k)) =
      fun i => ((time (x i) + t*stepTime k i : ℝ):ℂ) + ((r*y i:ℝ):ℂ)*Complex.I := by
    funext i
    unfold complexShift
    rw [shifted_time]
  simp_rw [sliceWave,e,shifted_space]
  exact tube_filter (h.analytic v _) b (tube_decay h c hk v _) hm (step_mono k n) p
    (fun i => time (x i)) _ j

end

section
open Hierarchy WilsonTube
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {m : ℝ}

def shiftedTests (k : ℕ) (t : ℝ) (q : Fin n → YangMills.TestFunction)
    (i : Fin n) : YangMills.TestFunction :=
  SchwartzMoves.move (t • WilsonTime.along (stepTime k i)) (q i)

theorem move_tensor (q : Fin n → YangMills.TestFunction) (f : 𝓢(Points n,ℂ))
    (e : ∀ x, f x = tensorTest q x) (k : ℕ) (t : ℝ) (x : Points n) :
    SchwartzMoves.move (t • velocities (stepTime k)) f x = tensorTest (shiftedTests k t q) x := by
  change f (x - t • velocities (stepTime k)) = _
  rw [e]
  rfl

theorem field_filter (h : T.Reconstructed) (a : TemperedTube T)
    (c : Cluster T m) (hm : 0 < m) {k : ℕ} (hk : n = k+k)
    {ψ : 𝓢(ℝ,ℂ)} (p : WilsonFrequency.InWindow m ψ)
    (v : Fin n → T.Tag) (q : Fin n → YangMills.TestFunction) :
    (∫ t : ℝ, 𝓕 ψ t * T.theory.fields.vacuumExpectation
      (fun i => T.toLabel (v i).1 (v i).2) (shiftedTests k t q)) = 0 := by
  let y := fun i : Fin n => (i.val : ℝ)
  have hy : StrictMono y := fun i j hij => Nat.cast_lt.mpr hij
  obtain ⟨f,e⟩ := a.products q
  choose S b using a.boundary v y hy
  have r := WilsonBoundary.boundary (slice_continuous a v y hy) (slice_bounded a v y hy)
    b (𝓕 ψ) f (velocities (stepTime k)) (slice_filter h a c hm hk p v y hy)
  have eq (t : ℝ) : S (SchwartzMoves.move (t • velocities (stepTime k)) f) =
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2)
        (shiftedTests k t q) := by
    refine tendsto_nhds_unique (b _) ((h.boundary v y hy (shiftedTests k t q)).congr ?_)
    intro s
    simp_rw [move_tensor q f e]
    rfl
  simp_rw [eq] at r
  exact r

end

section
variable {L : FieldLabels} {H : HilbertSpace}

/-- A step in joint test coordinates is exactly translation of the
right factor, with the left factor unchanged. -/
theorem shifted_word (A : WightmanTheory H L) (u w : FieldWord L) (t : ℝ) :
    (List.ofFn fun i : Fin (u ++ w).length => (((u ++ w).get i).1,
      shiftedTests u.length t (fun j => ((u ++ w).get j).2) i)) =
      u ++ moveWord A (WilsonTime.along t) w := by
  apply List.ext_getElem
  · simp [moveWord]
  intro i h1 h2
  rw [List.getElem_ofFn]
  simp only [List.get_eq_getElem,shiftedTests,stepTime]
  by_cases hi : i < u.length
  · rw [List.getElem_append_left hi,List.getElem_append_left hi,ite_eq_left hi]
    have e : WilsonTime.along 0 = 0 := by ext; simp [WilsonTime.along]
    rw [e,smul_zero]
    have q (f : YangMills.TestFunction) : SchwartzMoves.move 0 f = f :=
      SchwartzMap.ext fun x => congrArg f (sub_zero x)
    rw [q]
  · rw [List.getElem_append_right (le_of_not_gt hi),List.getElem_append_right (le_of_not_gt hi),
      ite_eq_right hi,along_scale,mul_one]
    simp only [moveWord,List.getElem_map]
    refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
    dsimp only
    rw [A.poincare.pullback,(A.poincare.translationCoordinates _).1,
      (A.poincare.translationCoordinates _).2,inv_one]
    rfl

end

section
open Hierarchy WilsonTube
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {m : ℝ}

/-- Vanishing after filtering just the balanced products of fields. -/
def FieldCancellation (T : Hierarchy C) (ψ : 𝓢(ℝ,ℂ)) : Prop :=
  ∀ {n k : ℕ}, n = k+k → ∀ (v : Fin n → T.Tag) (q : Fin n → YangMills.TestFunction),
    (∫ t : ℝ, 𝓕 ψ t * T.theory.fields.vacuumExpectation
      (fun i => T.toLabel (v i).1 (v i).2) (shiftedTests k t q)) = 0

theorem pair_cancel (h : T.Reconstructed) {ψ : 𝓢(ℝ,ℂ)} (b : FieldCancellation T ψ)
    (u w : Word T) (e : u.length = w.length) :
    (∫ t : ℝ, 𝓕 ψ t * expectation T.theory
      (u ++ moveWord T.theory (WilsonTime.along t) w)) = 0 := by
  let r := u ++ w
  let q := fun i : Fin r.length => (r.get i).2
  choose v hv using fun i : Fin r.length => h.covers (r.get i).1
  have hk : r.length = u.length + u.length := by simp [r,e]
  have f (t : ℝ) : T.theory.fields.vacuumExpectation
      (fun i => T.toLabel (v i).1 (v i).2) (shiftedTests u.length t q) =
      expectation T.theory (u ++ moveWord T.theory (WilsonTime.along t) w) := by
    unfold FieldSystem.vacuumExpectation expectation
    simp_rw [hv]
    rw [show (List.ofFn fun i : Fin r.length => ((r.get i).1,shiftedTests u.length t q i)) =
      _ from shifted_word T.theory u w t]
  simp_rw [← f]
  exact b hk v q

theorem char_cancel (h : T.Reconstructed)
    (fixed : ∀ z v, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation z) v = v)
    {ψ : 𝓢(ℝ,ℂ)} (b : FieldCancellation T ψ)
    (w : Word T) :
    (∫ t : ℝ, 𝓕 ψ t * charFun (energyLaw T (T.theory.fields.vector w).val) t) = 0 := by
  have e (t : ℝ) : charFun (energyLaw T (T.theory.fields.vector w).val) t =
      expectation T.theory (adjointWord T.theory w ++ moveWord T.theory (WilsonTime.along t) w) := by
    rw [time_coefficient h]
    let x := (T.theory.fields.vector w).val
    change ⟪x,T.theory.translations.operator (WilsonTime.along (- -t)) x⟫_ℂ = _
    rw [neg_neg,translation_word T.theory h.axioms fixed,adjointWord_eq h.axioms]
  simp_rw [e]
  exact pair_cancel h b _ _ (by simp [adjointWord])

theorem gap_of_filters (h : T.Reconstructed)
    (fixed : ∀ z v, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation z) v = v)
    (hm : 0 < m) (a : ∀ ψ, WilsonFrequency.InWindow m ψ → FieldCancellation T ψ) :
    Disjoint (operatorEnergies T) (Ioo 0 m) := by
  obtain ⟨ψ,p,q⟩ := WilsonFrequency.spectral_test hm
  exact (compact_gap_window h isOpen_Ioo).mpr fun w _ =>
    (q _).mp (char_cancel h fixed (a ψ p) w)

end

section
open Hierarchy WilsonTube
open scoped SchwartzMap FourierTransform

variable {n : ℕ} {T : Hierarchy C} {m : ℝ}

/-- A pointwise Euclidean exponential rate for balanced blocks implies
an open gap of the same size in the operator spectrum of the Hamiltonian. -/
theorem gap_of_cluster (h : T.Reconstructed) (a : TemperedTube T)
    (c : Cluster T m) (hm : 0 < m) :
    Disjoint (operatorEnergies T) (Ioo 0 m) := by
  apply gap_of_filters h a.fixed hm
  intro ψ p n k hk v q
  exact field_filter h a c hm hk p v q

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.tube_decay
#print axioms WilsonPublicCheck.field_filter
#print axioms WilsonPublicCheck.char_cancel
#print axioms WilsonPublicCheck.gap_of_cluster
