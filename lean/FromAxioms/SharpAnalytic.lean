import FromAxioms.TimeVectors
import FromAxioms.CrossDerivative

/-!
# Analyticity of scalar moments at sharp times

Within the ordered tube the scalar moment is jointly continuous in
the complex times and in all the spatial profiles. Its partial time
derivatives remain continuous in these variables and holomorphic along
each complex line. No bound on a spatial derivative of an arbitrary
profile is used.
-/
namespace FromAxioms.SharpAnalytic
open TimeGaps (Points sequence gaps)
open SectionDecay (Profiles Times)
open SliceMaps (Spatial)
open HeatWords (domain)
open ScalarHamiltonian (K vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open Filter Topology Complex
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t}

def tube (k : ℕ) := {z : Points k | gaps 0 z ∈ domain (Fin k)}

theorem linear (k : ℕ) : Differentiable ℂ (fun z : Points k => gaps 0 z) := by
  refine differentiable_pi.mpr fun i => ?_
  unfold gaps TimeGaps.previous
  split_ifs <;> fun_prop

theorem opened : IsOpen (tube k) := FiniteTube.open_domain.preimage (linear k).continuous

variable (A : Model ht)

def vec (z : Points k) (g : Profiles k) := SlicePath.ket A 0 (sequence z g)

def M (z : Points k) (g : Profiles k) : ℂ := ⟪vacuum A,vec A z g⟫_ℂ

variable {z : Points k}

theorem read (p : z ∈ tube k) (g : Profiles k) :
    vec A z g = SliceTube.V A (SliceMaps.word some g) (gaps 0 z) :=
  TimeGaps.identify A p _

theorem equal (p : z ∈ tube k) (g : Profiles k) :
    M A z g = SlicePath.moment A (sequence z g) :=
  SlicePath.vacuum_pair A (TimeGaps.origin p _)

theorem diff_vec (p : z ∈ tube k) (g : Profiles k) :
    DifferentiableAt ℂ (fun x => vec A x g) z := by
  have a := (SliceTube.holomorphic A (SliceMaps.word some g)).differentiableAt
    (FiniteTube.open_domain.mem_nhds (show gaps 0 z ∈ domain (Fin k) from p))
  exact (a.comp z (linear _ z)).congr_of_eventuallyEq
    (eventually_of_mem (opened.mem_nhds p) fun _ q => read A q g)

theorem diff (p : z ∈ tube k) (g : Profiles k) :
    DifferentiableAt ℂ (fun x => M A x g) z :=
  (innerSL ℂ (vacuum A)).differentiableAt.comp z (diff_vec A p g)

private theorem vanishing {Y : Type} [NormedAddCommGroup Y] {C : Points k → ℝ}
    (c : Continuous C) (z : Points k) (g : Fin k → Y) :
    Tendsto (fun x : Points k × (Fin k → Y) => C x.1 * Fintype.card (Fin k) *
      max ‖x.2‖ ‖g‖ ^ (Fintype.card (Fin k)-1) * ‖x.2-g‖) (𝓝 (z,g)) (𝓝 0) := by
  have e : Continuous (fun x : Points k × (Fin k → Y) => C x.1 * Fintype.card (Fin k) *
      max ‖x.2‖ ‖g‖ ^ (Fintype.card (Fin k)-1) * ‖x.2-g‖) := by fun_prop
  simpa using e.tendsto (z,g)

private theorem joint_of_bound {Y H : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : Points k → (Fin k → Y) → H)
    (z : Points k) (g : Fin k → Y) (a : ContinuousAt (fun x => f x g) z)
    {C : Points k → ℝ} (c : Continuous C)
    (l : ∀ᶠ x in 𝓝 z, ∃ M : MultilinearMap ℝ (fun _ : Fin k => Y) H,
      0 ≤ C x ∧ (∀ u, ‖M u‖ ≤ C x * ∏ i, ‖u i‖) ∧ ∀ u, f x u = M u) :
    ContinuousAt (Function.uncurry f) (z,g) := by
  have j : Tendsto (fun x : Points k × (Fin k → Y) => f x.1 x.2 - f x.1 g)
      (𝓝 (z,g)) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (vanishing c z g)
    filter_upwards [(continuous_fst.tendsto (z,g)).eventually l] with x hx
    obtain ⟨M,b,r,e⟩ := hx
    rw [e,e]
    exact M.norm_image_sub_le_of_bound b r _ _
  change Tendsto (fun x : Points k × (Fin k → Y) => f x.1 x.2) (𝓝 (z,g)) (𝓝 (f z g))
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using
    j.add (a.tendsto.comp (continuous_fst.tendsto (z,g)))

theorem joint_vec (p : z ∈ tube k) (g : Profiles k) :
    ContinuousAt (Function.uncurry (vec A)) (z,g) := by
  obtain ⟨r,h,u,a⟩ := FiniteTube.depth (show gaps 0 z ∈ domain (Fin k) from p)
  obtain ⟨d,B,b,m⟩ := SliceMaps.bound (ι := Fin k) A k
  let C (x : Points k) := B * (1+‖gaps 0 x‖)^d / r^d
  have d₀ := (linear k).continuous
  have c : Continuous C := by unfold C; fun_prop
  refine joint_of_bound (Y := Spatial) (H := K A) (vec A) z g (diff_vec A p g).continuousAt c ?_
  have l : ∀ᶠ x in 𝓝 z, ∀ i, r ≤ -(gaps 0 x i).im :=
    eventually_all.mpr fun i =>
      (((continuous_im.comp ((continuous_apply i).comp d₀)).neg.tendsto
        z).eventually_const_lt (a i)).mono fun _ j => j.le
  filter_upwards [l] with x hx
  have o : x ∈ tube k := fun i => neg_pos.mp (h.trans_le (hx i))
  refine ⟨SliceMaps.multi A some (show gaps 0 x ∈ domain (Fin k) from o),
    by unfold C; positivity, ?_, read A o⟩
  exact m some (gaps 0 x) r h u hx

theorem joint (p : z ∈ tube k) (g : Profiles k) :
    ContinuousAt (Function.uncurry (M A)) (z,g) :=
  (innerSL ℂ (vacuum A)).continuous.continuousAt.comp (joint_vec A p g)

def change (z : Points k) (i : Fin k) (w : ℂ) := Function.update z i (z i+w)

@[simp] theorem change_zero (z : Points k) (i : Fin k) : change z i 0 = z := by
  simp [change]

theorem change_diff (i : Fin k) :
    Differentiable ℂ (fun x : Points k × ℂ => change x.1 i x.2) := by
  refine differentiable_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst j; simp only [change,Function.update_self]; fun_prop
  simp only [change,Function.update_of_ne h]
  fun_prop

def D (i : Fin k) (z : Points k) (g : Profiles k) :=
  deriv (fun w => M A (change z i w) g) 0

theorem derivative (p : z ∈ tube k) (i : Fin k) (g : Profiles k) :
    HasDerivAt (fun w => M A (change z i w) g) (D A i z g) 0 := by
  have a : Differentiable ℂ (change z i) :=
    (change_diff i).comp (differentiable_const _ |>.prodMk differentiable_id)
  exact ((diff A (show change z i 0 ∈ tube k by rwa [change_zero]) g).comp 0
    (a 0)).hasDerivAt

theorem joint_D (p : z ∈ tube k) (i : Fin k) (g : Profiles k) :
    ContinuousAt (Function.uncurry (D A i)) (z,g) := by
  let f : (Points k × Profiles k) × ℂ → Points k := fun x => change x.1.1 i x.2
  have c : Continuous f := (change_diff i).continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  change ContinuousAt (fun x : Points k × Profiles k =>
    deriv (fun w => M A (change x.1 i w) x.2) 0) (z,g)
  refine CrossDerivative.continuous (x := (z,g)) (F := fun x w => M A (change x.1 i w) x.2) ?_
  filter_upwards [c.continuousAt.preimage_mem_nhds (opened.mem_nhds
    (show f ((z,g),0) ∈ tube k by simpa [f] using p))] with x hx
  have q : change x.1.1 i x.2 ∈ tube k := hx
  have g₁ := (joint A q x.1.2).comp (x := x) (f := fun y => (f y,y.1.2))
    (c.prodMk (continuous_snd.comp continuous_fst)).continuousAt
  have g₂ := (diff A q x.1.2).comp x.2 (f := fun w => change x.1.1 i w)
    (((change_diff i).comp ((differentiable_const x.1.1).prodMk differentiable_id)) x.2)
  exact ⟨g₁,g₂⟩

theorem line_D (i : Fin k) (g : Profiles k) {Z : ℂ → Points k}
    (d : Differentiable ℂ Z) {w : ℂ} (p : Z w ∈ tube k) :
    DifferentiableAt ℂ (fun u => D A i (Z u) g) w := by
  let f (x : ℂ × ℂ) := change (Z x.1) i x.2
  have a : Differentiable ℂ f :=
    (change_diff i).comp ((d.comp differentiable_fst).prodMk differentiable_snd)
  refine CrossDerivative.analytic (f := fun u v => M A (change (Z u) i v) g) ?_
  filter_upwards [(a.continuous.tendsto (w,0)).eventually
    (opened.eventually_mem (show f (w,0) ∈ tube k by simpa [f] using p))] with x hx
  have e := (diff A hx g).comp x (a x)
  exact ⟨e.continuousAt,e.comp x.2 (f := fun w => (x.1,w)) (((differentiable_const x.1).prodMk differentiable_id) x.2),
    e.comp x.1 (f := fun w => (w,x.2)) ((differentiable_id.prodMk (differentiable_const x.2)) x.1)⟩

end
end FromAxioms.SharpAnalytic
