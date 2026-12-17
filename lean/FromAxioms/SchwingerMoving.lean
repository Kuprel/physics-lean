import FromAxioms.SchwingerParameters

/-!
# The joint boundary in three times and four spatial displacements

Take the supremum over the closed interval of common depths. Continuity
and homogeneity in the four profiles turn polynomial translation costs
into a single integrable bound for each joint Schwartz test.
-/
namespace FromAxioms.SchwingerMoving
open Filter Topology MeasureTheory
open ChainFields (sources)
open SchwingerParameters
open FiniteIdentity (Distribution Represents)
open SchwartzSlice (slice)
open SmearFourth (Weak)
noncomputable section
variable {t : ℝ} (ht : Weak t) (a : Setup)

abbrev Space := Fin 4 → ℝ
abbrev Test := MixedTesting.Test (Fin 4) (Fin 3)
abbrev Joint := Test →L[ℂ] ℂ

def move (f : Probes a.width) (x : Space) : Probes a.width :=
  fun i => MovingChains.move (x i) (f i)

theorem continuous (f : Probes a.width) : Continuous (move a f) := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  exact (SchwartzMoves.orbit (f i).val).comp (continuous_const.prodMk (continuous_apply i))

theorem slow (f : Probes a.width) : MixedTesting.Slow (move a f) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_pi_nhds.mp (MovingChains.slow (fun _ : Unit => i) (fun _ => f i)) ()

def path : C(Inputs a,C(unitInterval,ℂ)) :=
  ContinuousMap.curry ⟨_,layer_joint ht a⟩

theorem balance (f : Probes a.width) (p : FiniteEdge.Test (Fin 3)) (k n : ℕ) (x : Space) :
    path ht a (((1+‖x‖)^n)⁻¹ • f,(1+‖x‖)^(n*4+k) • p) =
    (1+‖x‖)^k • path ht a (f,p) := by
  ext y
  change layer ht a _ _ y = (1+‖x‖)^k • layer ht a f p y
  rw [scale]
  unfold layer
  rw [SchwingerDepth.scale,smul_smul,inv_pow,← pow_mul,pow_add,
    inv_mul_cancel_left₀ (by positivity)]

theorem zero : path ht a (0,0) = 0 := by
  ext y
  change layer ht a 0 0 y = 0
  simpa only [zero_smul,layer] using SchwingerDepth.scale (tube ht a 0) (law ht a 0) 0 y 0

def sectionAt (f : Probes a.width) (p : Test) (x : Space) :=
  path ht a (move a f x,slice x p)

theorem varies (f : Probes a.width) (p : Test) : Continuous (sectionAt ht a f p) :=
  (path ht a).continuous.comp ((continuous a f).prodMk (SchwartzSlice.continuous p))

theorem rapid (f : Probes a.width) (p : Test) (k : ℕ) :
    Tendsto (fun x => (1+‖x‖)^k • sectionAt ht a f p x) (cocompact _) (𝓝 0) := by
  have u : Tendsto (fun q : ℕ × Space => (1+‖q.2‖)^(q.1*4+k) • slice q.2 p)
      (atTop.curry (cocompact _)) (𝓝 0) :=
    Tendsto.curry (f := fun n x => (1+‖x‖)^(n*4+k) • slice x p)
      (Eventually.of_forall fun n => SchwartzSlice.decay _ _)
  have v := ((path ht a).continuous.tendsto (0,0)).comp ((slow a f).prodMk_nhds u)
  simp only [Function.comp_def,zero,balance] at v
  intro s hs
  exact (eventually_curry_iff.mp (v.eventually hs)).exists.choose_spec

theorem envelope (f : Probes a.width) (p : Test) :
    Integrable (fun x => ‖sectionAt ht a f p x‖) := by
  let g (x : Space) := (‖sectionAt ht a f p x‖ : ℂ)
  have u : Integrable g := by
    apply MixedTesting.integrable (Complex.continuous_ofReal.comp (varies ht a f p).norm)
    intro k
    have r (x : Space) : ‖(1+‖x‖)^k‖ = (1+‖x‖)^k := Real.norm_of_nonneg (by positivity)
    simpa only [Function.comp_def,norm_smul,r,
      norm_zero,Complex.ofReal_zero,Complex.ofReal_mul,Complex.real_smul] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (rapid ht a f p k).norm
  simpa [g] using u.norm

def raw (f : Probes a.width) (p : Test) (y : ℝ) (x : Space) :=
  SchwartzEdge.pairing (FiniteEdge.slice (tube ht a (move a f x))) (slice x p) y

theorem raw_eq (f : Probes a.width) (p : Test) {y : ℝ} (u : y ∈ Set.Ioc (0:ℝ) 1) (x : Space) :
    raw ht a f p y x = sectionAt ht a f p x ⟨y,u.1.le,u.2⟩ :=
  (if_neg u.1.ne').symm

theorem limit (f : Probes a.width) (p : Test) :
    Tendsto (fun y => ∫ x, raw ht a f p y x) (𝓝[>] 0)
      (𝓝 (∫ x, law ht a (move a f x) (slice x p))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖sectionAt ht a f p x‖)
    ?_ ?_ (envelope ht a f p) (Eventually.of_forall fun x => trace ht a (move a f x) (slice x p))
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
    have c : Continuous (raw ht a f p y) := by
      rw [show raw ht a f p y = _ from funext (raw_eq ht a f p hy)]
      exact (varies ht a f p).eval continuous_const
    exact c.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
    exact Eventually.of_forall fun x => by
      rw [raw_eq ht a f p hy]
      exact ContinuousMap.norm_coe_le_norm _ _

def joint (f : Probes a.width) : Joint :=
  (MixedTesting.distribution (boundary_family ht a) (continuous a f) (slow a f)).choose

theorem evaluate (f : Probes a.width) (p : Test) :
    joint ht a f p = ∫ x, law ht a (move a f x) (slice x p) :=
  (MixedTesting.distribution (boundary_family ht a) (continuous a f) (slow a f)).choose_spec p

theorem boundary (f : Probes a.width) (p : Test) :
    Tendsto (fun y => ∫ x : Space, ∫ u : SchwingerProfiles.Gaps,
      p (x,u) * tube ht a (move a f x) (FiniteEdge.point y u)) (𝓝[>] 0)
      (𝓝 (joint ht a f p)) := by
  rw [evaluate]
  simpa only [raw,SchwartzEdge.pairing,FiniteEdge.slice,SchwartzSlice.apply] using limit ht a f p

end
end FromAxioms.SchwingerMoving
