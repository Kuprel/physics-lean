import CheckEuclidean
import CheckSites
import math.WilsonReplica

/-!
# Measuring fluctuations in the Wilson mixture

Two finite lists, one reflected, are taken far apart after the mesh and
volume limits. The phase law identifies their limit with a product within
one phase, integrated over phases. Four such correlations measure the
mean square change when one block moves. The signed combination need
not be positive at a finite cutoff.

The convergence and the implication from the finite estimate are proved
here. A bound on the integrals for the running coupling is still needed.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open YangMills
variable {g : GaugeGroup} {C : WilsonFamily g}

section
open Wilson

variable {n : ℕ} {T : Hierarchy C} {V : PeriodPointTable C} {p : ℕ → ℕ}

/-- First let the denominator index (second coordinate) go to infinity,
then pass to large physical periods (first coordinate). -/
def latticeLimit : Filter (ℕ × ℕ) := atTop.curry atTop

instance : latticeLimit.NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in latticeLimit, False := by rw [h]; simp
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp e).exists
  exact hk.exists.choose_spec

def pointSample (C : WilsonFamily g) (p : ℕ → ℕ) (v : Fin n → C.Token)
    (x : Points n) (a : ℕ × ℕ) :=
  C.finiteMoment a.2 (p a.1) v (orderNodes C a.2 (p a.1) x)

theorem fixed_limit (h : FixedPointReturns C V) (j : ℕ) (v : Fin n → C.Token)
    (x : Points n) (hx : x ∈ periodPatch C j n) :
    Tendsto (fun N => C.finiteMoment N j v (orderNodes C N j x)) atTop
      (𝓝 (periodValue V j v x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hd,ev⟩ := h.fixedPeriod j n v {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε
  filter_upwards [ev, Metric.tendsto_nhds.mp (positions_limit C j x hx.2) δ hd] with N e l
  exact e x (mem_singleton x) _ l

theorem point_limit (h : FixedPointReturns C V) (hp : StrictMono p)
    (v : Fin n → C.Token) (x : Points n) (hx : x ∈ WilsonFamily.separated n) {z : ℂ}
    (limit : Tendsto (fun k => periodValue V (p k) v x) atTop (𝓝 z)) :
    Tendsto (pointSample C p v x) latticeLimit (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [hp.tendsto_atTop.eventually (eventually_interior C x),
    Metric.tendsto_nhds.mp limit _ (half_pos hε)] with k b l
  filter_upwards [Metric.tendsto_nhds.mp (fixed_limit h (p k) v x ⟨hx,b⟩)
    _ (half_pos hε)] with N r
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add r l).trans_eq (add_halves _))

end

section
open Wilson Wilson.ObservablePhases

variable {n : ℕ} {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ}

/-- Unselected continuum moments are limits of actual site integrals,
in the prescribed order. -/
def Sampled (T : Hierarchy C) (p : ℕ → ℕ) : Prop :=
  ∀ {k : ℕ} (v : Fin k → C.Token) (x : Points k), x ∈ WilsonFamily.separated k →
    Tendsto (pointSample C p v x) latticeLimit (𝓝 (T.correlation none (T.project ∘ v) x))

def listPoints (w : ObservablePhases.Word C) : Points w.length :=
  WithLp.toLp 2 fun i => (w.get i).1

theorem separated_list {w : ObservablePhases.Word C} (h : (w.map Prod.fst).Nodup) :
    listPoints w ∈ WilsonFamily.separated _ := by
  intro i j e
  let liftIndex (a : Fin w.length) : Fin (w.map Prod.fst).length :=
    ⟨a.val,by simp⟩
  have z : liftIndex i = liftIndex j := by
    apply List.nodup_iff_injective_getElem.mp h
    simp only [liftIndex,List.getElem_map]
    exact e
  have hval := congrArg Fin.val z
  exact Fin.ext hval

def readSite (C : WilsonFamily g) (p : ℕ → ℕ) (w : ObservablePhases.Word C)
    (a : ℕ × ℕ) : ℂ :=
  pointSample C p (fun i => (w.get i).2) (listPoints w) a

theorem read_limit (h : Sampled T p) (w : ObservablePhases.Word C)
    (hw : (w.map Prod.fst).Nodup) :
    Tendsto (readSite C p w) latticeLimit (𝓝 (read T none w)) :=
  h (fun i => (w.get i).2) (listPoints w) (separated_list hw)

def pack (C : WilsonFamily g) (v : Fin n → C.Token) (x : Points n)
    (h : x ∈ WilsonFamily.separated n) : SeparatedWord C :=
  ⟨List.ofFn fun i => (x i,v i), by
    rw [List.map_ofFn,List.nodup_ofFn]
    exact h⟩

theorem read_ofFn (T : Hierarchy C) (s : Option T.Character)
    (f : Fin n → Spacetime × C.Token) :
    read T s (List.ofFn f) = T.correlation s (fun i => T.project (f i).2)
      (WithLp.toLp 2 fun i => (f i).1) := by
  generalize e : List.ofFn f = w
  have k : w.length = n := e ▸ List.length_ofFn
  have a (i : Fin w.length) : w.get i = f (Fin.cast k i) := by
    subst w
    simp [List.get_eq_getElem]
    exact congrArg f (Fin.ext rfl)
  unfold ObservablePhases.read
  subst n
  simp_rw [a]
  rfl

theorem signature_pack (T : Hierarchy C) (χ : T.Character)
    (v : Fin n → C.Token) (x : Points n) (h : x ∈ WilsonFamily.separated n) :
    signature T χ (pack C v x h) = T.correlation (some χ) (T.project ∘ v) x :=
  read_ofFn T _ (fun i => (x i,v i))

end

section
open Wilson Wilson.ObservablePhases

variable {n : ℕ} {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ}

/-- Two copies of a separated list, the second time-reflected and
translated by L physical time units. -/
def twoCopies (D : WilsonData B C) (u w : SeparatedWord C) (L : ℕ) :=
  train D ![u,w] ![false,true] L

def mirrorShift (L : ℕ) (x : Spacetime) : Spacetime :=
  (WithLp.toLp 2 fun i => if i = timeAxis then -x i else x i) + WilsonTime.along L

theorem mirrorShift_time (L : ℕ) (x : Spacetime) :
    time (mirrorShift L x) = -time x + L := by
  unfold mirrorShift
  rw [(along_add _ _).1]
  simp [time]

theorem mirrorShift_injective (L : ℕ) : Function.Injective (mirrorShift L) := by
  intro x y h
  unfold mirrorShift at h
  have e := add_right_cancel h
  ext i
  have f := congrArg (fun x : Spacetime => x i) e
  by_cases a : i = timeAxis <;> simpa [a] using f

theorem twoCopies_points (D : WilsonData B C) (u w : SeparatedWord C) (L : ℕ) :
    (twoCopies D u w L).map Prod.fst =
      u.val.map Prod.fst ++ ((w.val.map Prod.fst).reverse.map (mirrorShift L)) := by
  simp [twoCopies,train,reflected,List.ofFn_succ,mirrorShift,WilsonTime.along,
    timeAxis,List.map_map,Function.comp_def]

theorem twoCopies_separated (D : WilsonData B C) (u w : SeparatedWord C) :
    ∀ᶠ L in atTop, ((twoCopies D u w L).map Prod.fst).Nodup := by
  classical
  let U := u.val.map Prod.fst
  let Z := (w.val.map Prod.fst).reverse
  have a : ∀ᶠ L : ℕ in atTop, ∀ x ∈ U.toFinset, ∀ y ∈ Z.toFinset,
      time x + time y < L := by
    apply (eventually_all_finset U.toFinset).mpr
    intro x _
    apply (eventually_all_finset Z.toFinset).mpr
    intro y _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [a] with L hL
  rw [twoCopies_points,List.nodup_append']
  refine ⟨u.property,List.Nodup.map (mirrorShift_injective L) (List.nodup_reverse.mpr w.property),?_⟩
  intro x hx hx'
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
  have e := hL _ (List.mem_toFinset.mpr hx) _ (List.mem_toFinset.mpr hy)
  rw [mirrorShift_time] at e
  linarith

end

section
open Wilson Wilson.ObservablePhases

variable {n : ℕ} {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ}

/-- Separation is the last limit. The mesh is removed first at
each fixed period. -/
def copyLimit : Filter (ℕ × ℕ × ℕ) := atTop.curry latticeLimit

instance : copyLimit.NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in copyLimit, False := by rw [h]; simp
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp e).exists
  exact hk.exists.choose_spec

def copySite (D : WilsonData B C) (p : ℕ → ℕ) (u w : SeparatedWord C)
    (a : ℕ × ℕ × ℕ) := readSite C p (twoCopies D u w a.1) a.2

def crossRead (T : Hierarchy C) (u w : SeparatedWord C) : ℂ :=
  ∫ χ, signature T χ u * star (signature T χ w) ∂T.phaseMeasure

theorem copy_limit (h : Sampled T p) (l : Law D T) (u w : SeparatedWord C) :
    Tendsto (copySite D p u w) copyLimit (𝓝 (crossRead T u w)) := by
  have a : Tendsto (fun L => ObservablePhases.read T none (twoCopies D u w L)) atTop
      (𝓝 (crossRead T u w)) := by
    simpa [twoCopies,crossRead,Fin.prod_univ_two] using
        l.trains 2 ![u,w] ![false,true]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [twoCopies_separated D u w,Metric.tendsto_nhds.mp a _ (half_pos hε)] with L e b
  filter_upwards [Metric.tendsto_nhds.mp (read_limit h _ e) _ (half_pos hε)] with q hq
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hq b).trans_eq (add_halves _))

theorem signature_continuous (h : T.Reconstructed) (w : SeparatedWord C) :
    Continuous fun χ => signature T χ w :=
  h.characterContinuity (fun i => T.project (w.val.get i).2)
    (listPoints w.val) (separated_list w.property)

theorem cross_integrable (h : T.Reconstructed) (u w : SeparatedWord C) :
    Integrable (fun χ => signature T χ u * star (signature T χ w)) T.phaseMeasure := by
  have := h.normalized
  exact ((signature_continuous h u).mul (signature_continuous h w).star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end

section
open Wilson Wilson.ObservablePhases

variable {n : ℕ} {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ}

/-- Four raw Wilson integrals use the same two remote locations. Their
combination measures the mean square change across the phase distribution. -/
def squareSite (D : WilsonData B C) (p : ℕ → ℕ) (u w : SeparatedWord C)
    (a : ℕ × ℕ × ℕ) : ℝ :=
  ((copySite D p u u a - copySite D p u w a) -
   (copySite D p w u a - copySite D p w w a)).re

theorem cross_difference (h : T.Reconstructed) (u w : SeparatedWord C) :
    ((crossRead T u u - crossRead T u w) - (crossRead T w u - crossRead T w w)).re =
      ∫ χ, ‖signature T χ u - signature T χ w‖^2 ∂T.phaseMeasure := by
  have i := cross_integrable h
  let F := fun χ => ‖signature T χ u - signature T χ w‖^2
  have e : (crossRead T u u - crossRead T u w) - (crossRead T w u - crossRead T w w) =
      Complex.ofReal (∫ χ, F χ ∂T.phaseMeasure) := by
    unfold crossRead
    rw [← integral_sub (i u u) (i u w),← integral_sub (i w u) (i w w),
      ← integral_sub ((i u u).sub' (i u w)) ((i w u).sub' (i w w)),← integral_complex_ofReal]
    apply integral_congr_ae
    refine ae_of_all _ fun χ => ?_
    dsimp only [F]
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,star_sub]
    ring
  rw [e,Complex.ofReal_re]

theorem square_limit (h : T.Reconstructed) (s : Sampled T p) (l : Law D T)
    (u w : SeparatedWord C) :
    Tendsto (squareSite D p u w) copyLimit
      (𝓝 (∫ χ, ‖signature T χ u - signature T χ w‖^2 ∂T.phaseMeasure)) := by
  rw [← cross_difference h u w]
  exact (Complex.continuous_re.tendsto _).comp
    (((copy_limit s l u u).sub (copy_limit s l u w)).sub
      ((copy_limit s l w u).sub (copy_limit s l w w)))

end

section
open Wilson Wilson.ObservablePhases WilsonDyadic

variable {n : ℕ} {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {τ : ℝ}

theorem step_order (k : ℕ) (x : Points n) (hx : StrictMono fun i => time (x i))
    {t : ℝ} (ht : 0 ≤ t) :
    StrictMono fun i => time ((x + t • velocities (stepTime k) : Points n) i) := by
  simp_rw [shifted_time]
  exact strict_shift hx (step_mono k n) ht

def atShift (C : WilsonFamily g) (k : ℕ) (v : Fin n → C.Token) (x : Points n)
    (hx : StrictMono fun i => time (x i)) (t : ℝ) (ht : 0 ≤ t) : SeparatedWord C :=
  pack C v (x + t • velocities (stepTime k)) (strict_separated (step_order k x hx ht))

/-- A condition on finite Wilson integrals only. For each displacement
one may pass to its own cofinal set of triples (separation, period index,
mesh index) in the iterated filter. The time scale must be common. -/
def FiniteEstimate (D : WilsonData B C) (p : ℕ → ℕ) {τ : ℝ} (ht : 0 < τ) : Prop :=
  ∀ n k : ℕ, n = k+k → ∀ (v : Fin n → C.Token) (x : Points n)
    (hx : StrictMono fun i => time (x i)), ∃ A : ℝ, 0 ≤ A ∧
    ∀ i j : ℕ, j ≤ 2^i → ∃ᶠ a in copyLimit, squareSite D p
      (atShift C k v x hx (τ*grid i j) (mul_nonneg ht.le (grid_nonneg i j)))
      (atShift C k v x hx (τ*i) (mul_nonneg ht.le (Nat.cast_nonneg i))) a ≤ A*(1/16:ℝ)^i

def PhaseSquare (T : Hierarchy C) (τ : ℝ) : Prop :=
  ∀ n k : ℕ, n = k+k → ∀ (v : Fin n → T.Tag) (x : Points n),
    (StrictMono fun i => time (x i)) → MeanSquare T.phaseMeasure (fun χ t =>
      T.correlation (some χ) v (x + (τ*t) • velocities (stepTime k)))

theorem phase_square (h : T.Reconstructed) (s : Sampled T p) (l : Law D T)
    {ht : 0 < τ} (d : FiniteEstimate D p ht) : PhaseSquare T τ := by
  intro n k hk v x hx
  choose w hw using fun i => h.represents (v i)
  have e : T.project ∘ w = v := funext hw
  obtain ⟨A,hA,b⟩ := d n k hk w x hx
  refine ⟨A,hA,fun i j hj => ?_⟩
  have a := le_of_tendsto_of_frequently (square_limit h s l
    (atShift C k w x hx (τ*grid i j) (mul_nonneg ht.le (grid_nonneg i j)))
    (atShift C k w x hx (τ*i) (mul_nonneg ht.le (Nat.cast_nonneg i)))) (b i j hj)
  simp only [atShift,signature_pack,e] at a
  exact a

end

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.point_limit
#print axioms WilsonPublicCheck.copy_limit
#print axioms WilsonPublicCheck.square_limit
#print axioms WilsonPublicCheck.phase_square
