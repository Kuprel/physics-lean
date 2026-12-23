import math.WilsonLetters
import math.WilsonFrames

/-!
# Transport along the axis 1

Let Λ(z) be a linear map which depends on finitely many links in the slab 0 ≤ x₁ ≤ r. It
transports vector functions ψ along the axis 1: Zψ(z) = Λ(z) ψ(sʳz), with the unit shift s. Let θ
be the reflection of the axis 1. If Λ(θsʳz) is the adjoint of Λ(z), then Z is symmetric for the
reflected form of the axial law, and this form is nonnegative on the half space x₁ ≥ 0
(`Limit.frame`). So the growth of ⟨Zⁿψ,Zⁿψ⟩ controls the first step (`WilsonFrames`).
-/

set_option autoImplicit false

namespace Theory.WilsonRail
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open scoped InnerProductSpace
noncomputable section

/-! ## A weighted form -/

section
variable {X E : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [SecondCountableTopology X] in
theorem whole_int (Q : Measure X) [IsFiniteMeasure Q] {f : X → ℝ} (hf : Continuous f) :
    Integrable f Q :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The form ∫ w(z) ⟪φ(g z),ψ(z)⟫. -/
def duo (Q : Measure X) [IsFiniteMeasure Q] (w : C(X,ℝ)) (g : C(X,X)) :
    C(X,E) →ₗ[ℝ] C(X,E) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ ψ => ∫ z, w z * ⟪φ (g z),ψ z⟫_ℝ ∂Q)
    (fun φ φ' ψ => by
      rw [← integral_add (whole_int Q (by fun_prop)) (whole_int Q (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [ContinuousMap.add_apply]
      rw [inner_add_left,mul_add])
    (fun c φ ψ => by
      rw [smul_eq_mul,← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [ContinuousMap.smul_apply]
      rw [real_inner_smul_left]
      ring)
    (fun φ ψ ψ' => by
      rw [← integral_add (whole_int Q (by fun_prop)) (whole_int Q (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [ContinuousMap.add_apply]
      rw [inner_add_right,mul_add])
    (fun c φ ψ => by
      rw [smul_eq_mul,← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [ContinuousMap.smul_apply]
      rw [real_inner_smul_right]
      ring)

variable (Q : Measure X) [IsFiniteMeasure Q]

omit [SecondCountableTopology X] in
theorem duo_apply (w : C(X,ℝ)) (g : C(X,X)) (φ ψ : C(X,E)) :
    duo Q w g φ ψ = ∫ z, w z * ⟪φ (g z),ψ z⟫_ℝ ∂Q := rfl

omit [SecondCountableTopology X] in
theorem duo_one (g : C(X,X)) (φ ψ : C(X,E)) : duo Q 1 g φ ψ = ∫ z, ⟪φ (g z),ψ z⟫_ℝ ∂Q := by
  rw [duo_apply]
  simp only [ContinuousMap.one_apply,one_mul]

omit [SecondCountableTopology X] in
theorem mean_cont : Continuous fun f : C(X,ℝ) => ∫ z, f z ∂Q := by
  have h : LipschitzWith (Real.toNNReal (Q.real Set.univ)) fun f : C(X,ℝ) => ∫ z, f z ∂Q := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [Real.dist_eq,← integral_sub (whole_int Q f.continuous) (whole_int Q g.continuous),
      ← Real.norm_eq_abs,Real.coe_toNNReal _ measureReal_nonneg,mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z =>
      (ContinuousMap.norm_coe_le_norm (f-g) z).trans_eq (dist_eq_norm f g).symm)
  exact h.continuous

omit [SecondCountableTopology X] in
/-- The form is continuous on the diagonal. -/
theorem duo_cont (w : C(X,ℝ)) (g : C(X,X)) : Continuous fun ψ : C(X,E) => duo Q w g ψ ψ := by
  have c : Continuous fun ψ : C(X,E) => (⟨fun z => w z * ⟪ψ (g z),ψ z⟫_ℝ,by fun_prop⟩ : C(X,ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : C(X,E) × X => w p.2 * ⟪p.1 (g p.2),p.1 p.2⟫_ℝ
      fun_prop)
  exact (mean_cont Q).comp c

end

/-! ## The half space -/

section
variable [Extra] {G : Type} [TopologicalSpace G]

/-- Continuous functions of finitely many links with nonnegative coordinate along the axis 1. -/
def Half (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ C(Cell → G,E) where
  carrier := {F | ∃ s : Finset Cell, (∀ e ∈ s, 0 ≤ e.1 1) ∧ Sees s F}
  zero_mem' := ⟨∅,by simp,fun _ _ _ => rfl⟩
  add_mem' := by
    classical
    rintro F E ⟨s,hs,hF⟩ ⟨t,ht,hE⟩
    refine ⟨s ∪ t,fun e he => (Finset.mem_union.mp he).elim (hs e) (ht e),fun x y h => ?_⟩
    exact congrArg₂ (· + ·) (hF x y fun e he => h e (Finset.mem_union_left _ he))
      (hE x y fun e he => h e (Finset.mem_union_right _ he))
  smul_mem' := by
    rintro c F ⟨s,hs,hF⟩
    exact ⟨s,hs,fun x y h => congrArg (c • ·) (hF x y h)⟩

/-- r steps along the axis 1. -/
abbrev ahead (r : ℕ) : Axis → ℤ := r • unit 1

theorem ahead_time (r : ℕ) : ahead r 0 = 0 := by
  simp [ahead,unit,Ne.symm WilsonMidplane.apart]

theorem ahead_side (r : ℕ) : ahead r 1 = r := by simp [ahead,unit]

theorem ahead_add (r s : ℕ) : ahead (r+s) = ahead r + ahead s := add_smul r s _

omit [TopologicalSpace G] in
theorem shift_zero (z : Cell → G) : shift (ahead 0) z = z := by
  funext e
  simp [shift,ahead]

omit [TopologicalSpace G] in
theorem shift_shift (a b : Axis → ℤ) (z : Cell → G) : shift a (shift b z) = shift (a+b) z := by
  funext e
  simp only [shift,add_assoc]

omit [TopologicalSpace G] in
theorem shift_mirror [Group G] (r : ℕ) (z : Cell → G) :
    shift (ahead r) (reflectAlong 1 (shift (ahead r) z)) = reflectAlong 1 z := by
  funext e
  have k : (ahead r : Axis → ℤ) = Pi.single 1 (r:ℤ) := by
    funext a
    by_cases h : a = 1
    · subst h; simp [ahead,unit]
    simp [ahead,unit,h]
  have u (t : ℤ) : Function.update (e.1 + ahead r) 1 (t - r) + ahead r =
      Function.update e.1 1 t := by
    funext a
    by_cases h : a = 1
    · subst h; simp [k]
    simp [k,h]
  simp only [shift,reflectAlong]
  have e1 : (e.1 + ahead r) 1 = e.1 1 + r := by simp [k]
  rw [e1,show -(e.1 1 + (r:ℤ)) - 1 = (-(e.1 1) - 1) - r by ring,u,
    show -(e.1 1 + (r:ℤ)) = -(e.1 1) - r by ring,u]

end

/-! ## The transport -/

section
variable [Extra] {G E : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The transport ψ ↦ Λ(z) ψ(sʳz). -/
def trans (Λ : C(Cell → G,E →L[ℝ] E)) (r : ℕ) : C(Cell → G,E) →ₗ[ℝ] C(Cell → G,E) where
  toFun ψ := ⟨fun z => Λ z (ψ (shift (ahead r) z)),
    Λ.continuous.clm_apply (ψ.continuous.comp (shift_cont _))⟩
  map_add' _ _ := ContinuousMap.ext fun z => (Λ z).map_add _ _
  map_smul' c _ := ContinuousMap.ext fun z => (Λ z).map_smul c _

/-- The product of n translates of Λ. -/
def climb (Λ : (Cell → G) → E →L[ℝ] E) (r : ℕ) : ℕ → (Cell → G) → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | n+1, z => (Λ z).comp (climb Λ r n (shift (ahead r) z))

variable {Λ Λ' : C(Cell → G,E →L[ℝ] E)} {r : ℕ}

omit [Group G] in
theorem trans_apply (ψ : C(Cell → G,E)) (z : Cell → G) :
    trans Λ r ψ z = Λ z (ψ (shift (ahead r) z)) := rfl

omit [Group G] in
theorem trans_pow (n : ℕ) (ψ : C(Cell → G,E)) (z : Cell → G) :
    ((trans Λ r)^n) ψ z = climb Λ r n z (ψ (shift (ahead (n*r)) z)) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,Nat.zero_mul,shift_zero]
    rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,trans_apply,ih,shift_shift,← ahead_add,
      show n*r + r = (n+1)*r by ring]
    rfl

omit [Group G] in
theorem climb_cont {Λ : (Cell → G) → E →L[ℝ] E} (hΛ : Continuous Λ) (r n : ℕ) :
    Continuous (climb Λ r n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact hΛ.clm_comp (ih.comp (shift_cont _))

omit [Group G] in
theorem trans_cont [CompactSpace G] : Continuous (trans Λ r) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : C(Cell → G,E) × (Cell → G) => Λ p.2 (p.1 (shift (ahead r) p.2))
  have c := shift_cont (G := G) (ahead r)
  exact (Λ.continuous.comp continuous_snd).clm_apply
    (continuous_eval.comp (continuous_fst.prodMk (c.comp continuous_snd)))

omit [Group G] in
theorem trans_pow_cont [CompactSpace G] (n : ℕ) :
    Continuous fun ψ : C(Cell → G,E) => ((trans Λ r)^n) ψ := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact trans_cont.comp ih

/-- Λ is a function of finitely many links with nonnegative coordinate along the axis 1. -/
def Ahead (Λ : (Cell → G) → E →L[ℝ] E) : Prop :=
  ∃ s : Finset Cell, (∀ e ∈ s, 0 ≤ e.1 1) ∧ Sees s Λ

/-- Λ' is the adjoint of the mirror image of Λ in the slab from 0 to r. -/
def Faces (r : ℕ) (Λ Λ' : (Cell → G) → E →L[ℝ] E) : Prop :=
  ∀ z a b, ⟪Λ (reflectAlong 1 (shift (ahead r) z)) a,b⟫_ℝ = ⟪a,Λ' z b⟫_ℝ

omit [Group G] in
theorem Ahead.keep (h : Ahead Λ) {ψ : C(Cell → G,E)} (hψ : ψ ∈ Half E) :
    trans Λ r ψ ∈ Half E := by
  classical
  obtain ⟨s,hs,u⟩ := hψ
  obtain ⟨a,ha,v⟩ := h
  refine ⟨a ∪ s.image (moved (ahead r)),fun e he => ?_,fun x y k => ?_⟩
  · rcases Finset.mem_union.mp he with he | he
    · exact ha e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have := hs i hi
    change 0 ≤ (i.1 + ahead r) 1
    rw [Pi.add_apply,ahead_side]
    omega
  rw [trans_apply,trans_apply,v x y fun e he => k e (Finset.mem_union_left _ he),
    u (shift (ahead r) x) (shift (ahead r) y) fun e he =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]

end

/-! ## The reflected form -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

instance axial_probability [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map axial) :=
  Measure.isProbabilityMeasure_map (axial_cont (G := G)).measurable.aemeasurable

/-- The reflection of the axis 1. -/
def facingMap : C(Cell → G,Cell → G) := ⟨reflectAlong 1,along_cont 1⟩

variable (P) in
/-- The reflected form of the axial law. -/
def pr [IsProbabilityMeasure P] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    C(Cell → G,E) →ₗ[ℝ] C(Cell → G,E) →ₗ[ℝ] ℝ := duo (P.map axial) 1 facingMap

omit [T2Space G] in
theorem pr_apply [IsProbabilityMeasure P] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ ψ : C(Cell → G,E)) :
    pr P E φ ψ = ∫ z, ⟪φ (reflectAlong 1 z),ψ z⟫_ℝ ∂P.map axial := duo_one _ _ _ _

/-- The reflected form is nonnegative on vector functions of the half space. -/
theorem _root_.Theory.WilsonVacuum.Limit.pr_pos [IsProbabilityMeasure P] (h : Limit R ν β P)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : C(Cell → G,E)} (hψ : ψ ∈ Half E) : 0 ≤ pr P E ψ ψ := by
  obtain ⟨s,hs,u⟩ := hψ
  let b := stdOrthonormalBasis ℝ E
  let f (i) : C(Cell → G,ℝ) := ⟨fun z => ⟪ψ z,b i⟫_ℝ,by fun_prop⟩
  have t (i) := h.axial_positive (a := 1) WilsonMidplane.apart (s := s) (F := f i) hs
    fun x y k => by
      change ⟪ψ x,b i⟫_ℝ = ⟪ψ y,b i⟫_ℝ
      rw [u x y k]
  rw [pr_apply]
  refine (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => t i).trans_eq ?_
  have cr := along_cont (G := G) 1
  rw [← integral_finsetSum _ fun i _ => whole_int _ (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (real_inner_comm _ _)

theorem _root_.Theory.WilsonVacuum.Limit.pr_symm [IsProbabilityMeasure P] (h : Limit R ν β P)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ ψ : C(Cell → G,E)) :
    pr P E φ ψ = pr P E ψ φ := by
  have m := h.axial_mirror (a := 1) WilsonMidplane.apart
  have cr := along_cont (G := G) 1
  rw [pr_apply,pr_apply,← WilsonCharge.mean_real m (f := fun z => ⟪φ (reflectAlong 1 z),ψ z⟫_ℝ)
    (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [along_along,real_inner_comm]

/-- **The adjoint of a transport.** -/
theorem _root_.Theory.WilsonVacuum.Limit.pr_trans [IsProbabilityMeasure P] (h : Limit R ν β P)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    {Λ Λ' : C(Cell → G,E →L[ℝ] E)} (f : Faces r Λ Λ') (φ ψ : C(Cell → G,E)) :
    pr P E (trans Λ r φ) ψ = pr P E φ (trans Λ' r ψ) := by
  have m := h.axial_shift (ahead_time r)
  have cr := along_cont (G := G) 1
  have cs := shift_cont (G := G) (ahead r)
  rw [pr_apply,pr_apply,← WilsonCharge.mean_real m
    (f := fun z => ⟪trans Λ r φ (reflectAlong 1 z),ψ z⟫_ℝ) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [trans_apply,trans_apply,shift_mirror,f]

/-- **A mirror symmetric transport is a symmetric operator.** -/
theorem _root_.Theory.WilsonVacuum.Limit.frame [IsProbabilityMeasure P] (h : Limit R ν β P)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℕ}
    {Λ : C(Cell → G,E →L[ℝ] E)} (a : Ahead Λ) (f : Faces r Λ Λ) :
    Frame (pr P E) (Half E) (trans Λ r) where
  symm := h.pr_symm
  pos _ hx := h.pr_pos hx
  keep _ hψ := a.keep hψ
  adj := h.pr_trans f

omit [T2Space G] in
/-- The form after n steps is continuous. -/
theorem slow_cont [IsProbabilityMeasure P] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℕ} {Λ : C(Cell → G,E →L[ℝ] E)} (n : ℕ) :
    Continuous fun ψ : C(Cell → G,E) => pr P E (((trans Λ r)^n) ψ) (((trans Λ r)^n) ψ) :=
  (duo_cont (P.map axial) 1 facingMap).comp (trans_pow_cont n)

end

end
end Theory.WilsonRail
