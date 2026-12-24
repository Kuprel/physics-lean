import math.BoundaryDensity

/-!
# Holographic inequalities for geometric boundary measure

H is a common surface measure, for example codimension-one Hausdorff
measure including the gravitational constant. Each admissible bulk
region has a finite measurable interface and density zero, one half or
one H-almost everywhere, with one half precisely on its interface.
For the application the probabilities are normalized bulk volumes in
shrinking balls on the same cutoff slice.

The homology rule is minimization over regions with a given trace, for each
allowed boundary region. At any other boundary region the entropy is only a lower
bound for the areas. The bulk regions must allow Boolean regrouping. The allowed
boundary regions can be disconnected. We never need H to be finite on the whole
bulk or an assumption identifying area with a nonlocal perimeter.
-/
namespace Theory.HomologyCuts
open MeasureTheory Set Filter Topology
noncomputable section

structure SurfaceCuts (V B : Type*) [MeasurableSpace V] where
  H : Measure V
  sample : V → ℕ → Measure V
  prob : ∀ p n, IsProbabilityMeasure (sample p n)
  boundary : B → V
  valid : (V → Bool) → Prop
  surface : (V → Bool) → Set V
  meas : ∀ x, valid x → Measurable x
  measurable : ∀ x, valid x → MeasurableSet (surface x)
  finite : ∀ x, valid x → H (surface x) ≠ ⊤
  regular : ∀ x, valid x → ∀ᵐ p ∂H, RegularAt (sample p) x (surface x) p
  regroup : ∀ {x y z}, valid x → valid y → valid z → ∀ f, valid (f ∘ code x y z)
  entropy : (B → Bool) → ℝ
  allowed : (B → Bool) → Prop
  minimum : ∀ R, allowed R → ∃ x, x ∘ boundary = R ∧ H.real (surface x) = entropy R ∧ valid x
  lower : ∀ x, valid x → entropy (x ∘ boundary) ≤ H.real (surface x)

namespace SurfaceCuts
variable {V B : Type*} [MeasurableSpace V] (M : SurfaceCuts V B)
    {x y z : V → Bool}

def mark (x : V → Bool) : V → ℝ := (M.surface x).indicator 1

theorem integrable (h : M.valid x) : Integrable (M.mark x) M.H :=
  (integrable_indicator_iff (M.measurable x h)).mpr (integrableOn_const (M.finite x h))

theorem area (h : M.valid x) :
    M.H.real (M.surface x) = ∫ p, M.mark x p ∂M.H :=
  (integral_indicator_one (M.measurable x h)).symm

theorem interfaces (hx : M.valid x) (hy : M.valid y) (hz : M.valid z) :
    ∀ᵐ p ∂M.H, ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧
      ∀ f, M.mark (f ∘ code x y z) p / 2 = cost w f := by
  have h : ∀ᵐ p ∂M.H, ∀ f : Bits → Bool, RegularAt (M.sample p) (f ∘ code x y z)
      (M.surface (f ∘ code x y z)) p :=
    ae_all_iff.mpr (fun f => M.regular _ (M.regroup hx hy hz f))
  filter_upwards [h] with p hp
  let _ := M.prob p
  exact surface_interfaces (M.sample p) _ ((M.meas x hx).prodMk
    ((M.meas y hy).prodMk (M.meas z hz))) M.surface p hp

theorem submodular (hx : M.valid x) (hy : M.valid y) :
    M.H.real (M.surface (meet ∘ code x y y)) + M.H.real (M.surface (join ∘ code x y y)) ≤
      M.H.real (M.surface x) + M.H.real (M.surface y) := by
  have hm := M.regroup hx hy hy meet
  have hj := M.regroup hx hy hy join
  rw [M.area hm,M.area hj,M.area hx,M.area hy,
    ← integral_add (M.integrable hm) (M.integrable hj),
    ← integral_add (M.integrable hx) (M.integrable hy)]
  apply integral_mono_ae ((M.integrable hm).add (M.integrable hj))
    ((M.integrable hx).add (M.integrable hy))
  filter_upwards [M.interfaces hx hy hy] with p hp
  obtain ⟨w,hw,h⟩ := hp
  change M.mark _ p + M.mark _ p ≤ M.mark x p + M.mark y p
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
  rw [add_div,add_div,h meet,h join,show M.mark x p / 2 = _ from h first,
    show M.mark y p / 2 = _ from h second]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast ssa_bits i j) (hw i j)

theorem strong_subadditivity {R S : B → Bool} (hR : M.allowed R) (hS : M.allowed S) :
    M.entropy (fun b => R b && S b) + M.entropy (fun b => R b || S b) ≤
      M.entropy R + M.entropy S := by
  obtain ⟨x,rfl,hx,vx⟩ := M.minimum R hR
  obtain ⟨y,rfl,hy,vy⟩ := M.minimum S hS
  rw [← hx,← hy]
  exact (add_le_add (M.lower _ (M.regroup vx vy vy meet))
    (M.lower _ (M.regroup vx vy vy join))).trans (M.submodular vx vy)
end SurfaceCuts
end
end Theory.HomologyCuts
