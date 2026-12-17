import FromAxioms.SchwingerSpatial
import FromAxioms.SchwingerBoxes

/-!
# Connected signal on the ordered-test Hilbert space

Put the first of four separated probes on one side of the reflection
plane and the other three on the opposite side. Subtract the three
contractions in the right vector. The resulting matrix element is the
connected correlation for every forward displacement of the right
block, and has a nonvanishing real-time boundary value.
-/
namespace FromAxioms.SchwingerSignal
open Filter Topology Finset
open BulkDistribution (Plane Test Φ)
open BulkState (state)
open SmearFourth (Weak)
open SchwingerGrowth (Points Joint tensor)
open SchwingerDefect (connected two)
open SchwingerBoxes (Split)
open PlaneReflection (θ reflect)
open SchwingerShift (source ordered)
open SchwingerSpace (space insertTest flow)
open SchwingerClock (time)
open SchwingerSpatial (momentumFlow)
open scoped InnerProductSpace ContDiff
noncomputable section
variable {k : ℕ} {t : ℝ} (ht : Weak t) (hs : 2*t ≤ UniformClustering.radius)

def product (f : Fin k → Test) (c : ∀ i, HasCompactSupport ⇑(f i))
    (p : ∀ x : Points k, (∀ i, f i (x i) ≠ 0) → ordered x) : source k := by
  have h : HasCompactSupport (tensor (fun i => ⇑(f i))) := by
    apply HasCompactSupport.intro (isCompact_univ_pi fun i =>
      (show IsCompact (tsupport ⇑(f i)) from c i))
    intro x hx
    by_contra u
    exact hx (fun i _ => subset_tsupport ⇑(f i) (show f i (x i) ≠ 0 from
      fun z => u (prod_eq_zero (mem_univ i) z)))
  have d : ContDiff ℝ ∞ (tensor (fun i => ⇑(f i))) :=
    contDiff_prod (f := fun i => fun x : Points k => f i (x i))
      fun i _ => ((f i).smooth ⊤).comp (by fun_prop)
  refine ⟨h.toSchwartzMap d,fun x a => ?_⟩
  by_contra v
  exact a (p x fun i g => v (prod_eq_zero (mem_univ i) g))

def singleton (f : Test) (c : HasCompactSupport ⇑f) (u : ∀ z, f z ≠ 0 → 0 < z.1) : source 1 :=
  product (fun _ => f) (fun _ => c) (fun _x p =>
    ⟨fun i => u _ (p i),fun _ _ h => False.elim (h.ne (Subsingleton.elim _ _))⟩)

variable (b : Split)

def first := singleton (reflect (b.f 0))
  ((b.compact 0).comp_homeomorph θ.toHomeomorph) (by
    intro z h
    have e : -z.1 < 0 := b.before (θ z) (subset_tsupport _ h)
    exact neg_lt_zero.mp e)

def nextOne (i : Fin 3) := singleton (b.f i.succ) (b.compact i.succ)
  (fun z h => b.after i z (subset_tsupport _ h))

def lastThree := product (fun i : Fin 3 => b.f i.succ) (fun i => b.compact i.succ) (by
  intro x h
  refine ⟨fun i => b.after i _ (subset_tsupport _ (h i)),?_⟩
  intro i j p
  exact b.ordered _ _ (Fin.succ_lt_succ_iff.mpr p) _ (subset_tsupport _ (h i))
    _ (subset_tsupport _ (h j)))

def left := insertTest ht hs 1 (first b)
def right := insertTest ht hs 3 (lastThree b)
def one (i : Fin 3) := insertTest ht hs 1 (nextOne b i)

def euclidean (s r : ℝ) (x : space ht hs) :=
  ⟪left ht hs b,(flow ht hs).T s ((momentumFlow ht hs).U r x)⟫_ℂ

theorem coefficient (Q : source k) (f : Fin k → Test)
    (e : ⇑Q.val = tensor (fun i => ⇑(f i))) {s : ℝ} (p : 0 ≤ s) (r : ℝ) :
    euclidean ht hs b s r (insertTest ht hs k Q) =
      (state ht (Φ ht (b.f 0) * ∏ i, Φ ht (BulkTransport.translate (s,r) (f i))) : ℂ) := by
  have h : euclidean ht hs b s r (insertTest ht hs k Q) =
      (SchwingerFunctions.value t (SchwingerBlocks.pair (first b).val Q.val θ (s,r)) : ℂ) := by
    exact (congrArg (fun y => ⟪left ht hs b,(flow ht hs).T s y⟫_ℂ)
      (SchwingerSpatial.on_test ht hs r Q)).trans
      ((SchwingerSpace.matrix ht hs (first b) (SchwingerSpatial.spatial r Q) p).trans
        (congrArg (fun F => (SchwingerFunctions.value t F : ℂ))
          (SchwingerSpatial.displaced (first b) Q s r)))
  refine h.trans (congrArg Complex.ofReal ?_)
  have w := SchwingerBlocks.pure_pair ht hs (fun _ : Fin 1 => b.f 0) f (s,r)
  rw [Fin.prod_univ_one] at w
  have a : SchwingerBlocks.pair (first b).val Q.val θ (s,r) =
      SchwingerBlocks.pair (tensor (fun _ : Fin 1 => ⇑(b.f 0))) (tensor (fun i => ⇑(f i))) id (s,r) := by
    rw [e]
    funext x
    have j : ⇑(first b).val = tensor (fun _ : Fin 1 => ⇑(reflect (b.f 0))) := rfl
    have z (u : Plane) : reflect (b.f 0) (θ u) = b.f 0 u := by
      change b.f 0 (- -u.1,u.2) = _
      rw [neg_neg]
    simp only [SchwingerBlocks.pair,j,tensor,Fin.prod_univ_one,z,id_eq]
  rw [a]
  exact Tendsto.limUnder_eq w

def moved (a : Plane) : Fin 4 → Test :=
  Fin.cons (b.f 0) (fun i => BulkTransport.translate a (b.f i.succ))

theorem full {s : ℝ} (p : 0 ≤ s) (r : ℝ) :
    euclidean ht hs b s r (right ht hs b) =
      (state ht (∏ i, Φ ht (moved b (s,r) i)) : ℂ) := by
  rw [Fin.prod_univ_succ]
  exact coefficient ht hs b (lastThree b) (fun i => b.f i.succ) rfl p r

theorem single (i : Fin 3) {s : ℝ} (p : 0 ≤ s) (r : ℝ) :
    euclidean ht hs b s r (one ht hs b i) =
      (two ht (moved b (s,r) 0) (moved b (s,r) i.succ) : ℂ) := by
  have e := coefficient ht hs b (nextOne b i) (fun _ => b.f i.succ) rfl p r
  rw [Fin.prod_univ_one] at e
  exact e

theorem internal (a : Plane) (i j : Fin 3) :
    two ht (moved b a i.succ) (moved b a j.succ) = two ht (b.f i.succ) (b.f j.succ) := by
  have e := BulkTransport.invariant ht univ ![b.f i.succ,b.f j.succ] a
  rw [Fin.prod_univ_two,Fin.prod_univ_two] at e
  exact e

section Correction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def subtractPairs (x : E) (y : Fin 3 → E) :=
  x - ((two ht (b.f 2) (b.f 3) : ℂ) • y 0 + (two ht (b.f 3) (b.f 1) : ℂ) • y 1 +
    (two ht (b.f 1) (b.f 2) : ℂ) • y 2)

theorem corrected (z x : E) (y : Fin 3 → E) (T : E →L[ℂ] E) (V : E ≃ₗᵢ[ℂ] E) (a : Plane)
    (g : ⟪z,T (V x)⟫_ℂ = (state ht (∏ i, Φ ht (moved b a i)) : ℂ))
    (h : ∀ i : Fin 3, ⟪z,T (V (y i))⟫_ℂ = (two ht (moved b a 0) (moved b a i.succ) : ℂ)) :
    ⟪z,T (V (subtractPairs ht b x y))⟫_ℂ = (connected ht (moved b a) : ℂ) := by
  simp only [subtractPairs,map_sub,map_add,map_smul,inner_sub_right,inner_add_right,
    inner_smul_right,g,h]
  have c : connected ht (moved b a) = state ht (∏ i, Φ ht (moved b a i)) -
      (two ht (moved b a 0) (moved b a (0:Fin 3).succ) *
        two ht (moved b a (1:Fin 3).succ) (moved b a (2:Fin 3).succ) +
       two ht (moved b a 0) (moved b a (1:Fin 3).succ) *
        two ht (moved b a (2:Fin 3).succ) (moved b a (0:Fin 3).succ) +
       two ht (moved b a 0) (moved b a (2:Fin 3).succ) *
        two ht (moved b a (0:Fin 3).succ) (moved b a (1:Fin 3).succ)) := rfl
  rw [c,internal,internal,internal]
  push_cast
  ring

end Correction

def subtracted := subtractPairs ht b (right ht hs b) (one ht hs b)

theorem identity {s : ℝ} (p : 0 ≤ s) (r : ℝ) :
    euclidean ht hs b s r (subtracted ht hs b) = (connected ht (moved b (s,r)) : ℂ) :=
  @corrected t ht b (space ht hs) (space ht hs).normedAddCommGroup
    (space ht hs).innerProductSpace (left ht hs b) (right ht hs b) (one ht hs b)
    ((flow ht hs).T s) ((momentumFlow ht hs).U r) (s,r)
    (full ht hs b p r) (fun i => single ht hs b i p r)

def wave (r : ℝ) :=
  SchwingerClock.W ht hs (left ht hs b) ((momentumFlow ht hs).U r (subtracted ht hs b))

theorem holomorphic (r : ℝ) : DifferentiableOn ℂ (wave ht hs b r) HeatBoundary.lower :=
  SchwingerClock.analytic ht hs _ _

theorem continuous (r : ℝ) : Continuous (wave ht hs b r) := HeatBoundary.continuous _ _ _ _

theorem imaginary {s : ℝ} (p : 0 ≤ s) (r : ℝ) :
    wave ht hs b r (-(s:ℂ)*Complex.I) = (connected ht (moved b (s,r)) : ℂ) :=
  (HeatBoundary.imaginary (flow ht hs) (time ht hs) (left ht hs b)
    ((momentumFlow ht hs).U r (subtracted ht hs b)) s).trans (identity ht hs b p r)

theorem origin : wave ht hs b 0 0 = (connected ht b.f : ℂ) := by
  have e : moved b (0,0) = b.f := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      ext x
      exact congrArg (b.f j.succ) (sub_zero x)
  simpa only [e,Complex.ofReal_zero,neg_zero,zero_mul] using imaginary ht hs b le_rfl 0

theorem real (u r : ℝ) :
    wave ht hs b r u = ⟪left ht hs b,SchwingerSpatial.translate ht hs (u,r) (subtracted ht hs b)⟫_ℂ :=
  HeatBoundary.time (flow ht hs) (time ht hs) _ _ u

theorem along {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : HeatGenerator.Flow E) (U : Stone.Flow E) (x y : E) (u c : ℝ) :
    HeatBoundary.value F U x y ((u:ℂ) - c*Complex.I) = ⟪x,U.U u (F.T c y)⟫_ℂ := by
  rw [Stone.move]
  simp [HeatBoundary.value]

theorem at_depth (u r : ℝ) {c : ℝ} (p : 0 ≤ c) :
    wave ht hs b r ((u:ℂ) - c*Complex.I) =
      ⟪left ht hs b,SchwingerSpatial.translate ht hs (u,r)
        ((flow ht hs).T c (subtracted ht hs b))⟫_ℂ := by
  exact (along (flow ht hs) (time ht hs) (left ht hs b)
    ((momentumFlow ht hs).U r (subtracted ht hs b)) u c).trans
    (congrArg (fun v => ⟪left ht hs b,(time ht hs).U u v⟫_ℂ)
      (SchwingerSpatial.heat_commutes ht hs r p (subtracted ht hs b)))

/-- A nonzero holomorphic function on the lower half-plane cannot vanish
on any horizontal interval strictly inside it. -/
theorem detects {f : ℂ → ℂ} (a : DifferentiableOn ℂ f HeatBoundary.lower)
    {c : ℝ} (p : 0 < c) (h : f (-(c:ℂ)*Complex.I) ≠ 0)
    {u v : ℝ} (lt : u < v) :
    ∃ w ∈ Set.Ioo u v, f ((w:ℂ)-c*Complex.I) ≠ 0 := by
  by_contra! bad
  let L (r : ℝ) := (r:ℂ) - c*Complex.I
  have o : IsOpen HeatBoundary.lower := isOpen_lt Complex.continuous_im continuous_const
  have d : IsPreconnected HeatBoundary.lower :=
    (convex_halfSpace_lt Complex.imLm.isLinear 0).isPreconnected
  have i : L u ∈ HeatBoundary.lower := by
    change (L u).im < 0
    simpa [L] using p
  have e : Set.EqOn f (fun _ => 0) HeatBoundary.lower := by
    refine (a.analyticOnNhd o).eqOn_of_preconnected_of_mem_closure
      analyticOnNhd_const d i ?_
    have k : Continuous L := by unfold L; fun_prop
    apply mem_closure_of_tendsto ((k.tendsto u).mono_left (nhdsWithin_le_nhds (s := Set.Ioi u)))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds lt)] with r hr q
    refine ⟨bad r ⟨hr,q⟩,fun eq => ?_⟩
    have w := congrArg Complex.re (show L r = L u from eq)
    exact (show u < r from hr).ne (by simpa [L] using w.symm)
  exact h (e (PacketUniqueness.below p))

theorem inside {f : ℂ → ℂ} (a : Continuous f) (p : (f 0).re < 0) :
    ∃ c : ℝ, 0 < c ∧ (f (-(c:ℂ)*Complex.I)).re < 0 := by
  have e : Continuous (fun c : ℝ => (f (-(c:ℂ)*Complex.I)).re) :=
    Complex.continuous_re.comp (a.comp (by fun_prop))
  have h : ∀ᶠ c : ℝ in 𝓝 0, (f (-(c:ℂ)*Complex.I)).re < 0 :=
    e.continuousAt.eventually (gt_mem_nhds (by simpa using p))
  have q : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (q.and (eventually_nhdsWithin_of_eventually_nhds h)).exists

theorem on_lines (f : ℂ → ℂ) (g : ℝ → ℝ) (A : ℝ → ℝ → ℂ)
    (a : DifferentiableOn ℂ f HeatBoundary.lower) (k : Continuous f)
    (e : ∀ c : ℝ, 0 ≤ c → f (-(c:ℂ)*Complex.I) = (g c : ℂ))
    (w : ∀ c : ℝ, 0 ≤ c → ∀ u : ℝ, f ((u:ℂ)-c*Complex.I) = A c u)
    (p : (f 0).re < 0) :
    ∃ c : ℝ, 0 < c ∧ g c < 0 ∧ ∀ u v : ℝ, u < v → ∃ s ∈ Set.Ioo u v, A c s ≠ 0 := by
  obtain ⟨c,hc,h⟩ := inside k p
  have ne : f (-(c:ℂ)*Complex.I) ≠ 0 := fun eq => by
    rw [eq,Complex.zero_re] at h
    exact lt_irrefl _ h
  rw [e c hc.le,Complex.ofReal_re] at h
  refine ⟨c,hc,h,fun u v lt => ?_⟩
  obtain ⟨s,i,j⟩ := detects a hc ne lt
  exact ⟨s,i,fun z => j ((w c hc.le s).trans z)⟩

/-- Move the right block a little farther into the future. A strict
inequality persists. Real time for this vector is now a horizontal
line strictly inside the original domain of holomorphy. -/
theorem persistent (h : connected ht b.f < 0) :
    ∃ c : ℝ, 0 < c ∧ connected ht (moved b (c,0)) < 0 ∧
      ∀ u v : ℝ, u < v → ∃ w ∈ Set.Ioo u v,
        ⟪left ht hs b,SchwingerSpatial.translate ht hs (w,0)
          ((flow ht hs).T c (subtracted ht hs b))⟫_ℂ ≠ 0 := by
  exact on_lines (wave ht hs b 0) (fun c => connected ht (moved b (c,0)))
    (fun c u => ⟪left ht hs b,SchwingerSpatial.translate ht hs (u,0)
      ((flow ht hs).T c (subtracted ht hs b))⟫_ℂ)
    (holomorphic ht hs b 0) (continuous ht hs b 0)
    (fun _ p => imaginary ht hs b p 0) (fun _ p u => at_depth ht hs b u 0 p)
    ((congrArg Complex.re (origin ht hs b)).trans_lt h)

/-- The same four probes witness both the Euclidean cumulant and
a nontrivial continuation on the generated Hilbert space. -/
structure Signal : Prop where
  negative : connected ht b.f < 0
  analytic : ∀ r, DifferentiableOn ℂ (wave ht hs b r) HeatBoundary.lower
  continuous : ∀ r, Continuous (wave ht hs b r)
  euclidean : ∀ s : ℝ, 0 ≤ s → ∀ r,
    wave ht hs b r (-(s:ℂ)*Complex.I) = (connected ht (moved b (s,r)) : ℂ)
  boundary : ∀ u r : ℝ, wave ht hs b r u =
    ⟪left ht hs b,SchwingerSpatial.translate ht hs (u,r) (subtracted ht hs b)⟫_ℂ
  persists : ∃ c : ℝ, 0 < c ∧ connected ht (moved b (c,0)) < 0 ∧
    ∀ u v : ℝ, u < v → ∃ w ∈ Set.Ioo u v,
      ⟪left ht hs b,SchwingerSpatial.translate ht hs (w,0)
        ((flow ht hs).T c (subtracted ht hs b))⟫_ℂ ≠ 0

theorem nonzero : ∃ a, Signal ht hs a := by
  obtain ⟨a,p⟩ := SchwingerBoxes.separated ht hs
  exact ⟨a,p,holomorphic ht hs a,continuous ht hs a,fun _ q => imaginary ht hs a q,
    real ht hs a,persistent ht hs a p⟩

end
end FromAxioms.SchwingerSignal
