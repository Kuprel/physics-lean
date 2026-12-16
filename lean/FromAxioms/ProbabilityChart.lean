import FromAxioms.BitGeometry
import FromAxioms.WeightedReachability
import FromAxioms.ReconstructionInputs

/-!
# A calibrated weighted chart from measured bit probabilities

Use the laboratory total as the first coordinate. Reduce the actual
A7 probabilities to their affine span and homogenize this reduction.
The bit chart is then compact, full dimensional and normalized in exactly
the laboratory units. No normalization of an independently chosen chart
is inferred.
-/
namespace FromAxioms.ProbabilityChart
noncomputable section
open Set StateCount Apart StateFromTests WeightedReachability Symmetries

variable {A : StateCount.System} (w : Weight A)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- H007 for an existing chart is equivalent to matching just the total. -/
theorem unit_iff {S : Set V} (C : WeightedChart A S) :
    C.coords '' base w = (fun v => ((1:ℝ),v)) '' S ↔
      ∀ x ∈ base w, (C.coords x).1 = 1 := by
  constructor
  · intro h x hx
    obtain ⟨v,_,eq⟩ := h.subset (mem_image_of_mem _ hx)
    exact congrArg Prod.fst eq.symm
  · intro cal
    have eq : (weight C).total = w.total :=
      LinearMap.ext_on (base_spans w) fun x hx => (cal x hx).trans hx.2.symm
    have same : base w = base (weight C) := by rw [base,base,eq]
    rw [same]
    conv_rhs => rw [← normalized C,image_image]
    exact image_congr fun x hx => Prod.ext hx.2 rfl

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
    have hv : a.linear v = a v - a 0 := by simpa using a.linearMap_vsub v 0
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

/-- The finite test list is the same list in A7, A8 and the laboratory.
The displayed equality is the only identification of their readings. -/
theorem measured {S J T U : Type*} (E : Experiment S (base w) J T U)
    {n : ℕ} (tests : Fin n → U) (p : Fin n → Module.Dual ℝ A.Space)
    (matchReadings : ∀ x : base w, ∀ i, p i x.val = E.bit x (tests i))
    (a7 : SourceNode.A7 E tests) (a8 : SourceNode.A8 E tests) [Nonempty (base w)] :
    ∃ (D : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (K : Set D) (C : WeightedChart A K),
      FiniteShape K ∧ (weight C).total = w.total ∧
      C.coords '' base w = (fun v => ((1:ℝ),v)) '' K ∧
      ∃ a : D →ᵃ[ℝ] EuclideanSpace ℝ (Fin n), Function.Injective a ∧
        ∀ x : base w, a (C.coords x.val).2 = BitGeometry.points E tests x := by
  let q := (BitGeometry.euclidean n).toLinearMap.comp (LinearMap.pi p)
  have eq (x : base w) : q x.val = BitGeometry.points E tests x :=
    congrArg (BitGeometry.euclidean n) (funext (matchReadings x))
  have sep : InjOn q (base w) := by
    intro x hx y hy h
    exact congrArg Subtype.val (((BitGeometry.euclidean n).injective.comp a7)
      ((eq ⟨x,hx⟩).symm.trans (h.trans (eq ⟨y,hy⟩))))
  have img : q '' base w = range (BitGeometry.points E tests) := by
    ext u
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(eq _).symm⟩,
      by rintro ⟨x,rfl⟩; exact ⟨_,x.property,eq x⟩⟩
  have compact : IsCompact (q '' base w) := by
    rw [img,BitGeometry.points,range_comp]
    exact (BitGeometry.compact E tests a8).image (BitGeometry.euclidean n).continuous_of_finiteDimensional
  obtain ⟨D,K,C,shape,unit,image,a,inj,back⟩ :=
    reduce w q sep (Set.nonempty_coe_sort.mp inferInstance) compact
  exact ⟨D,K,C,shape,unit,image,a,inj,fun x => (back _ x.property).trans (eq x)⟩

end
end FromAxioms.ProbabilityChart
