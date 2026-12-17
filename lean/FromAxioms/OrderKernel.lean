import FromAxioms.OrderBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A multilinear kernel up to the real boundary of the central gap

Linearity in the profiles and holomorphy in the parallel time direction
pass to the closed central gap by continuity. Use absolute value to
extend the auxiliary real parameter across zero.
-/
namespace FromAxioms.OrderCut
open Function Filter Topology Complex Set
open SectionDecay (Profiles Times)
open SectionTransport (Operator)
open TimePlane (place)
open SharpAnalytic (M)
open ScalarTransfer (Model)
open SmearFourth (Weak)
noncomputable section
variable (c : OrderCut) {t y δ : ℝ} {ht : Weak t} (A : Model ht)

theorem close {f g : ℝ → ℂ} (a : Continuous f) (b : Continuous g)
    (e : ∀ x, 0 < x → f x = g x) (h : 0 ≤ δ) : f δ = g δ := by
  rcases h.eq_or_lt with p|p
  · subst δ
    refine tendsto_nhds_unique_of_eventuallyEq
      (a.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      (b.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using e x hx
  exact e _ p

def operator (r : Times c.size) (p : 0 < y) (a : 0 ≤ δ) : Operator c.size ℂ where
  toFun g := c.factor A r y δ g
  cont := c.partial_cont A r p δ
  map_update_add' := by
    intro _ g i x z
    refine close (c.continuous_gap A r p _) ((c.continuous_gap A r p _).add
      (c.continuous_gap A r p _)) (fun d h => ?_) a
    simp only [c.factorization A r p h,← SharpAnalytic.form_apply A
      (TimePlane.horizontal (c.ordered p h) r),Pi.add_apply,ContinuousMultilinearMap.map_update_add]
  map_update_smul' := by
    intro _ g i u x
    refine close (c.continuous_gap A r p _)
      ((show Continuous (fun _ : ℝ => u) from continuous_const).smul (c.continuous_gap A r p _)) (fun d h => ?_) a
    change _ = u • c.factor A r y d (update g i x)
    simp only [c.factorization A r p h,← SharpAnalytic.form_apply A
      (TimePlane.horizontal (c.ordered p h) r),ContinuousMultilinearMap.map_update_smul]

def kernel (δ : ℝ) : TimeKernel.Kernel c.size ℂ := fun r y =>
  if h : 0 < y then c.operator A r h (abs_nonneg δ) else 0

theorem read (δ : ℝ) (r : Times c.size) (p : 0 < y) (g : Profiles c.size) :
    c.kernel A δ r y g = c.factor A r y |δ| g := by
  rw [kernel,dif_pos p]
  rfl

theorem positive (a : 0 < δ) (r : Times c.size) (p : 0 < y) (g : Profiles c.size) :
    c.kernel A δ r y g = M A (place r (c.depths y δ)) g := by
  rw [c.read A δ r p,abs_of_pos a,c.factorization A r p a]

theorem growth : ∃ d B, 0 ≤ B ∧ ∀ δ : ℝ, TimeKernel.Bound (c.kernel A δ) d B := by
  obtain ⟨d,B,p,h⟩ := c.factor_growth A
  refine ⟨d,B,p,fun δ r g y a b => ?_⟩
  rw [c.read A _ _ a]
  exact h _ _ _ _ a b

theorem values {X : Type} [TopologicalSpace X] (p : 0 < y) (u : y ≤ 2)
    {d : X → ℝ} {r : X → Times c.size} {g : X → Profiles c.size}
    (a : Continuous d) (b : Continuous r) (h : Continuous g) :
    Continuous (fun x => c.kernel A (d x) (r x) y (g x)) := by
  obtain ⟨n,B,p₁,w⟩ := c.growth A
  refine TimeVectors.varying (C := fun x => B*(1+‖r x‖)^n / y^n) (by fun_prop)
    (fun _ => by positivity) (fun x f => ?_) (fun f => ?_) h
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact w (d x) (r x) f _ p u
  simp_rw [c.read A _ _ p]
  exact continuous_iff_continuousAt.mpr fun x =>
    c.factor_cont A b.continuousAt continuousAt_const a.abs.continuousAt p f

theorem hol_limit {f : ℝ → ℂ → ℂ} {U : Set ℂ} (o : IsOpen U)
    (a : ∀ z ∈ U, ContinuousAt (uncurry f) (0,z))
    (b : ∀ δ, 0 < δ → DifferentiableOn ℂ (f δ) U) :
    DifferentiableOn ℂ (f 0) U := by
  have t : TendstoLocallyUniformlyOn f (f 0) (𝓝[>] (0:ℝ)) U := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε p z hz => ?_
    have e : ∀ᶠ x : ℝ × ℂ in 𝓝 (0,z), dist (f 0 x.2) (f x.1 x.2) < ε := by
      have h := a z hz
      have b : ContinuousAt (fun x : ℝ × ℂ => f 0 x.2) (0,z) :=
        h.comp (x := (0,z)) (f := fun x : ℝ × ℂ => (0,x.2))
          (continuousAt_const.prodMk continuousAt_snd)
      exact (b.tendsto.dist h.tendsto).eventually_lt_const
        (by simpa only [uncurry,dist_self] using p)
    rw [Filter.Eventually,nhds_prod_eq] at e
    obtain ⟨S,s,T,u,w⟩ := mem_prod_iff.mp e
    exact ⟨T,mem_nhdsWithin_of_mem_nhds u,
      eventually_of_mem (mem_nhdsWithin_of_mem_nhds s) fun δ r x q => @w (δ,x) ⟨r,q⟩⟩
  exact t.differentiableOn (eventually_of_mem self_mem_nhdsWithin b) o

theorem hol (r : Times c.size) (g : Profiles c.size) (δ : ℝ) {z : ℂ} (p : z.im < 0) :
    DifferentiableAt ℂ (fun w : ℂ => c.kernel A δ (r+w.re • c.velocity) (-w.im) g) z := by
  let f (a : ℝ) (w : ℂ) := c.factor A (r+w.re • c.velocity) (-w.im) a g
  have o : IsOpen HeatBoundary.lower := isOpen_lt continuous_im continuous_const
  have d (a : ℝ) (b : 0 < a) : DifferentiableOn ℂ (f a) HeatBoundary.lower := by
    intro w hw
    have q := neg_pos.mpr (show w.im < 0 from hw)
    have m := TimePlane.horizontal (c.ordered q b) (r+w.re • c.velocity)
    rw [c.line_apply] at m
    apply DifferentiableAt.differentiableWithinAt
    apply ((SharpAnalytic.diff A m g).comp w (c.line_diff r a w)).congr_of_eventuallyEq
    filter_upwards [o.mem_nhds hw] with u hu
    unfold f
    rw [c.factorization A _ (neg_pos.mpr (show u.im < 0 from hu)) b,c.line_apply]
    rfl
  have a : DifferentiableOn ℂ (f |δ|) HeatBoundary.lower := by
    rcases (abs_nonneg δ).eq_or_lt with e|e
    · rw [← e]
      refine hol_limit o (fun w hw => ?_) d
      exact c.factor_cont A (x := ((0:ℝ),w)) (s := fun z => -z.2.im)
        (r := fun z => r+z.2.re • c.velocity) (d := Prod.fst)
        (by fun_prop) (by fun_prop) continuousAt_fst (neg_pos.mpr (show w.im < 0 from hw)) g
    exact d _ e
  refine (a.differentiableAt (o.mem_nhds p)).congr_of_eventuallyEq ?_
  filter_upwards [o.mem_nhds p] with w hw
  exact c.read A δ _ (neg_pos.mpr (show w.im < 0 from hw)) _

end
end FromAxioms.OrderCut
