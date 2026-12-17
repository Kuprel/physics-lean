import FromAxioms.TimeBoundary
import FromAxioms.TimeGaps

/-!
# Spacetime-smeared vectors of the interacting field

At positive depth the kernel is an ordered product of sharp fields
and complex time evolutions. Its norm boundary exists for all Schwartz
tests, and is a continuous multilinear map into the physical space.
-/
namespace FromAxioms.TimeVectors
open SectionDecay SectionTransport TimeGaps
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open MeasureTheory Filter Topology
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t}

private theorem varying_aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : X → ContinuousMultilinearMap ℝ (fun _ : Fin k => Y) E} {g : X → Fin k → Y} {C : X → ℝ}
    (a : Continuous C) (b : ∀ x, 0 ≤ C x) (h : ∀ x f, ‖M x f‖ ≤ C x * ∏ i, ‖f i‖)
    (c : ∀ f, Continuous (fun x => M x f)) (d : Continuous g) :
    Continuous (fun x => M x (g x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let B (u : X) := C u * Fintype.card (Fin k) *
    max ‖g u‖ ‖g x‖ ^ (Fintype.card (Fin k)-1) * ‖g u - g x‖
  have p : Tendsto B (𝓝 x) (𝓝 0) := by
    have e : Continuous B := by unfold B; fun_prop
    simpa [B] using e.tendsto x
  have e : Tendsto (fun u => M u (g u) - M u (g x)) (𝓝 x) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun u =>
      (M u).toMultilinearMap.norm_image_sub_le_of_bound (b u) (h u) (g u) (g x)) p
  simpa only [ContinuousAt,sub_add_cancel,zero_add] using e.add ((c (g x)).tendsto x)

theorem varying {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : X → Operator k E} {g : X → Profiles k} {C : X → ℝ}
    (a : Continuous C) (b : ∀ x, 0 ≤ C x) (h : ∀ x f, ‖M x f‖ ≤ C x * ∏ i, ‖f i‖)
    (c : ∀ f, Continuous (fun x => M x f)) (d : Continuous g) :
    Continuous (fun x => M x (g x)) :=
  varying_aux (Y := SliceMaps.Spatial) (M := M) (g := g) a b h c d

variable (A : Model ht)

def kernel (k : ℕ) : TimeKernel.Kernel k (K A) := fun r y =>
  if p : 0 < y then SliceMaps.operator A some (below r p) else 0

theorem value (r : Times k) {y : ℝ} (p : 0 < y) (g : Profiles k) :
    kernel A k r y g = SlicePath.ket A 0 (sequence (positions r y) g) := by
  rw [kernel,dif_pos p,identify A (below r p)]
  rfl

theorem read (r : Times k) {y : ℝ} (p : 0 < y) (g : Profiles k) :
    kernel A k r y g = SliceTube.V A (SliceMaps.word some g) (point r y) := by
  rw [kernel,dif_pos p]
  rfl

theorem growth_labels (k : ℕ) (lab : Fin k → Option (Fin k)) :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (r : Times k) (g : Profiles k) (y : ℝ),
      0 < y → y ≤ 2 → ‖SliceTube.V A (SliceMaps.word lab g) (point r y)‖ * y^d ≤
        B*(1+‖r‖)^d * ∏ i, ‖g i‖ := by
  obtain ⟨d,B,b,h⟩ := SliceMaps.bound (ι := Fin k) A k
  refine ⟨d,B*3^d*2^d,by positivity,fun r g y p u => ?_⟩
  have e := h lab (point r y) (y/2) (half_pos p) (by linarith) (depth r p) g
  have a := (pow_le_pow_left₀ (by positivity) (TimeGaps.bound r p u) d)
  refine (mul_le_mul_of_nonneg_right e (pow_pos p d).le).trans ?_
  rw [div_pow,div_div_eq_mul_div, mul_right_comm,div_mul_cancel₀ _ (pow_pos p _).ne']
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a b) (by positivity : 0 ≤ (2:ℝ)^d))
    (Finset.prod_nonneg fun i _ => norm_nonneg (g i))).trans_eq ?_
  rw [mul_pow]
  ring

theorem growth (k : ℕ) :
    ∃ d B, 0 ≤ B ∧ TimeKernel.Bound (kernel A k) d B := by
  obtain ⟨d,B,h,b⟩ := growth_labels A k some
  refine ⟨d,B,h,fun r g y p u => ?_⟩
  rw [read A r p]
  exact b r g y p u

theorem continuous {y : ℝ} (p : 0 < y) (u : y ≤ 2)
    {g : Times k → Profiles k} (h : Continuous g) :
    Continuous (fun r => kernel A k r y (g r)) := by
  obtain ⟨d,B,b,a⟩ := growth A k
  refine varying (C := fun r => B * (1+‖r‖)^d / y^d)
    (by fun_prop) (fun _ => by positivity) (fun r f => ?_) (fun f => ?_) h
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact a r f y p u
  simp_rw [read A _ p]
  exact (SliceTube.holomorphic A (SliceMaps.word some f)).continuousOn.comp_continuous
    (TimeGaps.continuous y) (fun r => below r p)

theorem family (k : ℕ) : TimeKernel.Family (kernel A k) speed := by
  refine ⟨fun a b F y p u => ?_,fun r g z hz => ?_,growth A k⟩
  · have c : Continuous (fun t : Times k => q (t-a-b) F) :=
      joint.comp (f := fun t : Times k => (t-a-b,F)) (by fun_prop)
    simpa only [Function.comp_def,Pi.add_apply,id_eq,add_sub_cancel_right] using
      ((continuous A p u c).comp (continuous_id.add (continuous_const (y := a)))).aestronglyMeasurable
  have p := neg_pos.mpr hz
  have e : gaps 0 (line r z) ∈ HeatWords.domain (Fin k) := by
    rw [← re_im]
    exact below _ p
  have d := (SliceTube.holomorphic A (SliceMaps.word some g)).differentiableAt
    (FiniteTube.open_domain.mem_nhds e)
  refine (d.comp z (TimeGaps.analytic r z)).congr_of_eventuallyEq ?_
  filter_upwards [(Complex.continuous_im.tendsto z).eventually_lt_const hz] with w hw
  rw [read A _ (neg_pos.mpr hw),point,re_im]
  rfl

def vector (k : ℕ) := TimeKernel.boundary (family A k)

theorem tendsto (F : Tests k) :
    Tendsto (TimeKernel.J (kernel A k) F) (𝓝[>] 0) (𝓝 (vector A k F)) :=
  (TimeKernel.convergence (family A k)).2 F

end
end FromAxioms.TimeVectors
