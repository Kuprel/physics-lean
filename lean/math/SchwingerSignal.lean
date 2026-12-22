import math.SchwingerSpatial
import math.SchwingerBoxes

/-!
# Connected signal on the ordered-test Hilbert space

Put the first of four separated probes on one side of the reflection
plane and the other three on the opposite side. Subtract the three
contractions in the right vector. The resulting matrix element is the
connected correlation for every forward displacement of the right
block, and has a nonvanishing real-time boundary value.
-/
namespace Theory.SchwingerSignal
open Filter Topology Finset
open BulkDistribution (Plane Test)

open SchwingerGrowth (Points Joint tensor)

open SchwingerBoxes (Split)
open PlaneReflection (θ reflect)
open SchwingerShift (source ordered)

open scoped InnerProductSpace ContDiff
noncomputable section
variable {k : ℕ} {t : ℝ}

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

def moved (a : Plane) : Fin 4 → Test :=
  Fin.cons (b.f 0) (fun i => BulkTransport.translate a (b.f i.succ))

theorem along {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : HeatGenerator.Flow E) (U : Stone.Flow E) (x y : E) (u c : ℝ) :
    HeatBoundary.value F U x y ((u:ℂ) - c*Complex.I) = ⟪x,U.U u (F.T c y)⟫_ℂ := by
  rw [Stone.move]
  simp [HeatBoundary.value]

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

end
end Theory.SchwingerSignal
