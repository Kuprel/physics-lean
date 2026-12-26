import math.WeightedReachability
import math.ReconstructionInputs

/-!
# A calibrated weighted chart from measured bit probabilities

Use the laboratory total as the first coordinate. Reduce the
separating probabilities to their affine span and homogenize this reduction.
The bit chart is then compact, full dimensional and normalized in exactly
the laboratory units. No normalization of an independently chosen chart
is inferred.
-/
namespace Theory.ProbabilityChart
noncomputable section
open Set StateCount Apart StateFromTests WeightedReachability Symmetries

variable {A : StateCount.System} (w : Weight A)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The base spans the whole space, so calibration fixes the total even
off the positive cone. -/
theorem weight_eq {S : Set V} (C : WeightedChart A S)
    (cal : ∀ x ∈ base w, (C.coords x).1 = 1) : (weight C).total = w.total :=
  LinearMap.ext_on (base_spans w) fun x hx => (cal x hx).trans hx.2.symm

theorem base_eq {S : Set V} (C : WeightedChart A S)
    (cal : ∀ x ∈ base w, (C.coords x).1 = 1) : base w = base (weight C) := by
  rw [base,base,weight_eq w C cal]

/-- Calibration of an existing chart is equivalent to matching just the total. -/
theorem unit_iff {S : Set V} (C : WeightedChart A S) :
    C.coords '' base w = (fun v => ((1:ℝ),v)) '' S ↔
      ∀ x ∈ base w, (C.coords x).1 = 1 := by
  constructor
  · intro h x hx
    obtain ⟨v,_,eq⟩ := h.subset (mem_image_of_mem _ hx)
    exact congrArg Prod.fst eq.symm
  · intro cal
    rw [base_eq w C cal]
    conv_rhs => rw [← normalized C,image_image]
    exact image_congr fun x hx => Prod.ext hx.2 rfl

/-- A calibrated chart identifies both the normalized preparations
and their extreme points, with no further input on tests. -/
theorem chart_states {S : Set V} (C : WeightedChart A S)
    (cal : ∀ x ∈ base w, (C.coords x).1 = 1) :
    BijOn (read C) (base w) S ∧ read C '' (base w).extremePoints ℝ = S.extremePoints ℝ := by
  rw [base_eq w C cal]
  have onto := normalized C
  refine ⟨⟨mapsTo_iff_image_subset.mpr onto.subset,separates _,onto.symm.subset⟩,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (pure _ hx.1).mp hx
  · intro hy
    obtain ⟨x,hx,rfl⟩ := onto.symm.subset hy.1
    exact ⟨x,(pure _ hx).mpr hy,rfl⟩

/-- The total and any separating normalized readings together distinguish
the entire cone, including the zero preparation. -/
def chart (p : A.Space →ₗ[ℝ] V) (sep : InjOn p (base w))
    (nonempty : (base w).Nonempty) : WeightedChart A (p '' base w) where
  coords := w.total.prod p
  faithful := by
    intro x hx y hy h
    have e : w.total x = w.total y := congrArg Prod.fst h
    by_cases zero : x = 0
    · rw [zero,map_zero] at e
      exact zero.trans (by by_contra ne; exact (w.pos y hy (Ne.symm ne)).ne e)
    have pos := w.pos x hx zero
    have ny : y ≠ 0 := by
      intro z
      rw [z,map_zero] at e
      exact pos.ne' e
    obtain ⟨a,ha,ax⟩ := normalize w hx zero
    obtain ⟨b,hb,by'⟩ := normalize w hy ny
    rw [← e] at by'
    have eq : p x = p y := congrArg Prod.snd h
    rw [ax,by',map_smul,map_smul] at eq
    rw [ax,by',sep ha hb (smul_right_injective _ pos.ne' eq)]
  image := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases h : x = 0
      · obtain ⟨a,ha⟩ := nonempty
        exact ⟨0,le_rfl,_,mem_image_of_mem p ha,by simp [h]⟩
      obtain ⟨a,ha,ax⟩ := normalize w hx h
      refine ⟨_,(w.pos x hx h).le,_,mem_image_of_mem p ha,?_⟩
      exact Prod.ext (mul_one _).symm ((congrArg p ax).trans (map_smul _ _ _))
    · rintro ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,A.scale hx.1 t ht,by rw [map_smul]; exact congrArg (t • ·) (Prod.ext hx.2 rfl)⟩

variable [FiniteDimensional ℝ V]

/-- Convert a normalized linear readout to full-dimensional coordinates,
carrying the subtraction of the affine origin with the measured weight. -/
theorem reduce (p : A.Space →ₗ[ℝ] V) (sep : InjOn p (base w))
    (nonempty : (base w).Nonempty) (compact : IsCompact (p '' base w)) :
    ∃ (D : Submodule ℝ V) (K : Set D) (C : WeightedChart A K),
      FiniteShape K ∧ (weight C).total = w.total ∧
      C.coords '' base w = (fun v => ((1:ℝ),v)) '' K ∧
      ∃ a : D →ᵃ[ℝ] V, Function.Injective a ∧ ∀ x ∈ base w, a (C.coords x).2 = p x := by
  obtain ⟨D,a,inj,_,image,_,shape⟩ := BitGeometry.reduce (nonempty.image p)
    compact ((base_convex w).linear_image p)
  let r := a.linear.leftInverse.comp (p - w.total.smulRight (a 0))
  have decode {x : A.Space} (hx : x ∈ base w) {v : D} (eq : a v = p x) : r x = v := by
    have hv : a.linear v = a v - a 0 := by simpa using a.linear_apply_vsub v 0
    change a.linear.leftInverse (p x - w.total x • a 0) = _
    rw [hx.2,one_smul,← eq,← hv]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr
      (a.linear_injective_iff.mpr inj)) _
  have back (x) (hx : x ∈ base w) : a (r x) = p x := by
    obtain ⟨v,_,eq⟩ := image.symm.subset (mem_image_of_mem p hx)
    rwa [decode hx eq]
  have faithful : InjOn r (base w) := by
    intro x hx y hy eq
    apply sep hx hy
    rw [← back x hx,← back y hy,eq]
  have cover : r '' base w = a ⁻¹' (p '' base w) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(back x hx).symm⟩
    · rintro ⟨x,hx,eq⟩
      exact ⟨x,hx,decode hx eq.symm⟩
  rw [← cover] at shape
  let C := chart w r faithful nonempty
  exact ⟨D,_,C,shape,rfl,(unit_iff w C).mpr (fun x hx => hx.2),a,inj,back⟩
end
end Theory.ProbabilityChart
