import math.WilsonInfinite
import math.WilsonMirror
import math.ReflectionGap

/-!
# Transfer operator of a reflection positive lattice state

Configurations live on the links of ℤ^d. Take any probability measure which is invariant
under time shifts and time reflection and is reflection positive. Local observables of
the half space of nonnegative times then form a dense part of a Hilbert space, and one
time step is a self-adjoint contraction T which fixes the vacuum.

`Realizes.gap_iff` is an exact criterion for a mass gap. For q ≥ 0 the bound
‖T ψ‖ ≤ q ‖ψ‖ holds for all ψ orthogonal to the vacuum if and only if the connected
correlations of every local observable with its later copies are at most C qⁿ. The
constant C may depend on the observable in any way.

Nothing here depends on the size of a coupling.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Time reflection on ℤ^d -/

/-- The link read by the reflected configuration at e. -/
def flip [Extra] (e : Cell) : Cell :=
  (Function.update e.1 0 (if e.2 = 0 then -(e.1 0) - 1 else -(e.1 0)),e.2)

/-- Reversal of the time axis. Time links are inverted. -/
def reflect [Extra] {G : Type} [Group G] (x : Cell → G) : Cell → G :=
  fun e => if e.2 = 0 then (x (flip e))⁻¹ else x (flip e)

theorem flip_flip [Extra] (e : Cell) : flip (flip e) = e := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h
    simp only [flip,Function.update_self]
    split_ifs <;> omega
  simp [flip,h]

theorem flip_shift [Extra] (e : Cell) (n : ℤ) :
    flip (e.1 + Pi.single 0 n,e.2) = ((flip e).1 + Pi.single 0 (-n),e.2) := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h
    simp only [flip,Function.update_self,Pi.add_apply,Pi.single_eq_same]
    split_ifs <;> omega
  simp [flip,h]

theorem wrap_flip [Extra] (L : ℕ) (e : Cell) : WilsonMirror.origin (wrap L e) = wrap L (flip e) := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h
    simp only [WilsonMirror.origin,wrap,flip,Function.update_self]
    change (if e.2 = 0 then _ else _) = _
    split_ifs <;> push_cast <;> rfl
  simp [WilsonMirror.origin,wrap,flip,h]

section
variable [Extra]
variable {G : Type} [Group G]

theorem reflect_reflect (x : Cell → G) : reflect (reflect x) = x := by
  funext e
  have h : (flip e).2 = e.2 := rfl
  by_cases k : e.2 = 0 <;> simp [reflect,h,k,flip_flip]

theorem shift_reflect (x : Cell → G) (n : ℤ) :
    shift (Pi.single 0 n) (reflect x) = reflect (shift (Pi.single 0 (-n)) x) := by
  funext e
  simp only [shift,reflect,flip_shift]
  rfl

theorem unroll_mirror (L : ℕ) (x : Link L → G) :
    unroll L (WilsonMirror.mirror x) = reflect (unroll L x) := by
  funext e
  change (if e.2 = 0 then _ else _) = if e.2 = 0 then _ else _
  rw [wrap_flip]
  rfl

variable [TopologicalSpace G]

theorem reflect_cont [IsTopologicalGroup G] : Continuous (reflect (G := G)) := by
  refine continuous_pi fun e => ?_
  unfold reflect
  split_ifs
  · exact (continuous_apply _).inv
  exact continuous_apply _

end

/-! ## Observables of the half space -/

section
variable [Extra]
variable (G : Type) [TopologicalSpace G]

/-- Continuous complex observables of finitely many links at nonnegative times. -/
def Half : Submodule ℂ C(Cell → G,ℂ) where
  carrier := {F | ∃ s : Finset Cell, (∀ e ∈ s, 0 ≤ e.1 0) ∧
    ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y}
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

variable {G}

/-- The constant observable. -/
def one : Half G := ⟨1,∅,by simp,fun _ _ _ => rfl⟩

/-- The same observable one time step later. -/
def later : Half G →ₗ[ℂ] Half G where
  toFun F := ⟨F.1.comp (shiftMap (Pi.single 0 1)),by
    classical
    obtain ⟨s,hs,h⟩ := F.2
    refine ⟨s.image fun e => (e.1 + Pi.single 0 1,e.2),fun e he => ?_,fun x y q => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have := hs i hi
      simp only [Pi.add_apply,Pi.single_eq_same]
      omega
    exact h _ _ fun e he => q _ (Finset.mem_image_of_mem _ he)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem later_apply (F : Half G) (x : Cell → G) :
    (later F).1 x = F.1 (shift (Pi.single 0 1) x) := rfl

theorem later_pow (n : ℕ) (F : Half G) (x : Cell → G) :
    ((later^n) F).1 x = F.1 (shift (Pi.single 0 (n:ℤ)) x) := by
  induction n generalizing F with
  | zero =>
    have h : shift (Pi.single 0 ((0:ℕ):ℤ)) x = x := by funext e; simp [shift]
    rw [h]
    rfl
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,ih,later_apply]
    have k : (Pi.single 0 1 : Axis → ℤ) + Pi.single 0 (n:ℤ) = Pi.single 0 ((n+1 : ℕ) : ℤ) := by
      rw [add_comm,← Pi.single_add,Nat.cast_succ]
    congr 1
    funext e
    simp only [shift,add_assoc,k]

end

/-! ## Reflective states -/

section
variable [Extra]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A probability measure on configurations of ℤ^d with the symmetries and the positivity
needed for a transfer operator in time. -/
structure Reflective (P : Measure (Cell → G)) : Prop where
  prob : IsProbabilityMeasure P
  shifted : ∀ n : ℤ, MeasurePreserving (shift (Pi.single 0 n)) P P
  reflected : MeasurePreserving reflect P P
  positive : ∀ (s : Finset Cell) (F : C(Cell → G,ℝ)), (∀ e ∈ s, 0 ≤ e.1 0) → Uses s F →
    0 ≤ ∫ x, F (reflect x) * F x ∂P

variable {P : Measure (Cell → G)}

omit [Group G] [IsTopologicalGroup G] in
/-- A continuous map which preserves the mean of every continuous observable preserves the state. -/
theorem preserve [T2Space G] [IsProbabilityMeasure P] {m : (Cell → G) → Cell → G}
    (hm : Continuous m) (h : ∀ f : C(Cell → G,ℝ), ∫ x, f (m x) ∂P = ∫ x, f x ∂P) :
    MeasurePreserving m P P := by
  have := Measure.isProbabilityMeasure_map (μ := P) hm.measurable.aemeasurable
  refine ⟨hm.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hm.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h f.toContinuousMap

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
theorem mean_comp {m : (Cell → G) → Cell → G} (h : MeasurePreserving m P P) (f : C(Cell → G,ℂ)) :
    ∫ x, f (m x) ∂P = ∫ x, f x ∂P := by
  rw [← integral_map h.measurable.aemeasurable f.continuous.aestronglyMeasurable,h.map_eq]

omit [Group G] [IsTopologicalGroup G] in
theorem cont_int {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] {f : (Cell → G) → E} (h : Continuous f) : Integrable f P :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The reflected inner product on observables of the half space. -/
abbrev Reflective.form (h : Reflective P) : PreInnerProductSpace.Core ℂ (Half G) where
  inner F E := ∫ x, conj (F.1 (reflect x)) * E.1 x ∂P
  conj_inner_symm F E := by
    have c := reflect_cont (G := G)
    have k := mean_comp h.reflected ⟨fun x => conj (F.1 (reflect x)) * E.1 x,by fun_prop⟩
    simp only [ContinuousMap.coe_mk,reflect_reflect] at k
    change conj (∫ x, conj (E.1 (reflect x)) * F.1 x ∂P) = _
    rw [← k,← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul,Complex.conj_conj,mul_comm]
  re_inner_nonneg F := by
    have p := h.prob
    have c := reflect_cont (G := G)
    obtain ⟨s,up,u⟩ := F.2
    have a := h.positive s ⟨fun x => (F.1 x).re,by fun_prop⟩ up
      (fun x y q => congrArg Complex.re (u x y q))
    have b := h.positive s ⟨fun x => (F.1 x).im,by fun_prop⟩ up
      (fun x y q => congrArg Complex.im (u x y q))
    refine (add_nonneg a b).trans_eq ?_
    simp only [ContinuousMap.coe_mk]
    rw [← integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]
    refine Eq.trans ?_ (integral_re (cont_int (P := P)
      (f := fun x => conj (F.1 (reflect x)) * F.1 x) (by fun_prop)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  add_left F E K := by
    have p := h.prob
    have c := reflect_cont (G := G)
    refine Eq.trans ?_ (integral_add (cont_int (P := P)
      (f := fun x => conj (F.1 (reflect x)) * K.1 x) (by fun_prop)) (cont_int
      (f := fun x => conj (E.1 (reflect x)) * K.1 x) (by fun_prop)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (F.1 _ + E.1 _) * _ = _
    rw [map_add,add_mul]
  smul_left F E c := by
    refine Eq.trans ?_ (integral_const_mul _ _)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (c * F.1 _) * _ = _
    rw [map_mul,mul_assoc]

/-- The time step is symmetric for the reflected inner product. -/
theorem Reflective.symm (h : Reflective P) (F E : Half G) :
    h.form.inner (later F) E = h.form.inner F (later E) := by
  have c := reflect_cont (G := G)
  have d (a : Axis → ℤ) := shift_cont (G := G) a
  have k := mean_comp (h.shifted (-1))
    ⟨fun x => conj (F.1 (reflect x)) * E.1 (shift (Pi.single 0 1) x),by fun_prop⟩
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) k
  have z : shift (Pi.single 0 1) (shift (Pi.single 0 (-1)) x) = x := by
    funext e
    simp [shift,add_assoc,← Pi.single_add]
  simp only [ContinuousMap.coe_mk,later_apply,shift_reflect,z]

/-! ## The Hilbert space and the transfer operator -/

/-- A Hilbert space with a map from observables and an operator T. The map carries the
reflected inner product of P to the inner product, and T is one step in time. -/
structure Realizes (P : Measure (Cell → G)) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (vec : Half G →ₗ[ℂ] H) (T : H →L[ℂ] H) : Prop where
  dense : DenseRange vec
  pairing : ∀ F E, ⟪vec F,vec E⟫_ℂ = ∫ x, conj (F.1 (reflect x)) * E.1 x ∂P
  step : ∀ F, T (vec F) = vec (later F)
  self : IsSelfAdjoint T
  norm : ‖T‖ ≤ 1
  unit : ‖vec one‖ = 1
  fixed : T (vec one) = vec one

/-- Connected correlation of an observable with its copy n time steps later. -/
def connected (P : Measure (Cell → G)) (F : Half G) (n : ℕ) : ℂ :=
  ∫ x, conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 (n:ℤ)) x) ∂P -
    (∫ x, conj (F.1 (reflect x)) ∂P) * ∫ x, F.1 x ∂P

/-- Every reflective state has a transfer operator. -/
theorem Reflective.realize (h : Reflective P) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : Half G →ₗ[ℂ] H) (T : H →L[ℂ] H), Realizes P vec T := by
  have p := h.prob
  obtain ⟨H,_,_,_,j,hj,e⟩ := ReflectionGap.realize h.form
  have orbit (F : Half G) : ∃ b : ℝ, ∀ n : ℕ, ‖⟪j F,j ((later^n) F)⟫_ℂ‖ ≤ b := by
    refine ⟨‖F.1‖ * ‖F.1‖,fun n => ?_⟩
    rw [e]
    have b := norm_integral_le_of_norm_le_const (μ := P) (C := ‖F.1‖ * ‖F.1‖)
      (f := fun x => conj (F.1 (reflect x)) * ((later^n) F).1 x)
      (Eventually.of_forall fun x => by
        rw [norm_mul,RCLike.norm_conj,later_pow]
        exact mul_le_mul (F.1.norm_coe_le_norm _) (F.1.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _))
    rw [probReal_univ,mul_one] at b
    exact b
  have sym (F E : Half G) : ⟪j (later F),j E⟫_ℂ = ⟪j F,j (later E)⟫_ℂ := by
    rw [e,e]
    exact h.symm F E
  obtain ⟨T,step,self,norm⟩ := ReflectionGap.transfer hj sym orbit
  have unit : ‖j one‖ = 1 := by
    have a : ⟪j one,j one⟫_ℂ = 1 := by
      rw [e]
      change ∫ _, conj (1:ℂ) * 1 ∂P = 1
      simp
    have b := inner_self_eq_norm_sq (𝕜 := ℂ) (j one)
    rw [a] at b
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (b.symm.trans (by simp))
  have fix : later (one : Half G) = one := rfl
  exact ⟨H,_,_,_,j,T,hj,e,step,ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self,
    norm,unit,by rw [step,fix]⟩

namespace Realizes
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem symm (h : Realizes P vec T) (x y : H) : ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h.self x y

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem connected_eq (h : Realizes P vec T) (F : Half G) (n : ℕ) :
    ⟪vec F,vec ((later^n) F)⟫_ℂ - ⟪vec F,vec one⟫_ℂ * ⟪vec one,vec F⟫_ℂ = connected P F n := by
  simp only [h.pairing,connected,later_pow]
  congr 2
  · exact integral_congr_ae (Eventually.of_forall fun x => mul_one _)
  · exact integral_congr_ae (Eventually.of_forall fun x => by simp [one])

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem decay (h : Realizes P vec T) {q : ℝ}
    (d : ∀ F, ∃ C : ℝ, ∀ n, ‖connected P F n‖ ≤ C * q^n) (F : Half G) : ∃ C : ℝ, ∀ n : ℕ,
      ‖⟪vec F,vec ((later^n) F)⟫_ℂ - ⟪vec F,vec one⟫_ℂ * ⟪vec one,vec F⟫_ℂ‖ ≤ C * q^n := by
  obtain ⟨C,hC⟩ := d F
  exact ⟨C,fun n => by rw [h.connected_eq]; exact hC n⟩

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem step_pow (h : Realizes P vec T) (n : ℕ) (F : Half G) :
    (T^n) (vec F) = vec ((later^n) F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,h.step,← Module.End.mul_apply,← pow_succ']

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem fixed_pow (h : Realizes P vec T) (n : ℕ) : (T^n) (vec one) = vec one := by
  rw [h.step_pow]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,Module.End.mul_apply]; exact ih

/-- The state of an observable with its vacuum part removed. -/
def _root_.Theory.WilsonVacuum.excite (vec : Half G →ₗ[ℂ] H) (F : Half G) : H :=
  vec F - ⟪vec one,vec F⟫_ℂ • vec one

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem vacuum_self (h : Realizes P vec T) : ⟪vec one,vec one⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,h.unit]
  norm_num

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem excite_orth (h : Realizes P vec T) (F : Half G) : ⟪vec one,excite vec F⟫_ℂ = 0 := by
  rw [excite,inner_sub_right,inner_smul_right,h.vacuum_self,mul_one,sub_self]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
/-- Connected correlations are matrix elements of the powers of T off the vacuum. -/
theorem connected_excite (h : Realizes P vec T) (F : Half G) (n : ℕ) :
    connected P F n = ⟪excite vec F,(T^n) (excite vec F)⟫_ℂ := by
  have m : ⟪vec one,vec ((later^n) F)⟫_ℂ = ⟪vec one,vec F⟫_ℂ := by
    rw [← h.step_pow,← ReflectionGap.power_symm T h.symm,h.fixed_pow]
  rw [← h.connected_eq]
  simp only [excite,map_sub,map_smul,h.fixed_pow,h.step_pow,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,h.vacuum_self,m,inner_conj_symm]
  ring

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
/-- **Criterion for a mass gap.** The bound on T away from the vacuum is equivalent to decay
of the connected correlations of each observable, with any prefactor. -/
theorem gap_iff (h : Realizes P vec T) {q : ℝ} (hq : 0 ≤ q) :
    (∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ q * ‖ψ‖) ↔
      ∀ F, ∃ C : ℝ, ∀ n, ‖connected P F n‖ ≤ C * q^n := by
  constructor
  · intro g F
    let ψ := excite vec F
    have b (n : ℕ) : ⟪vec one,(T^n) ψ⟫_ℂ = 0 ∧ ‖(T^n) ψ‖ ≤ q^n * ‖ψ‖ := by
      induction n with
      | zero => exact ⟨h.excite_orth F,by simp⟩
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp]
        refine ⟨by rw [← h.symm,h.fixed,ih.1],(g _ ih.1).trans ?_⟩
        rw [pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2 hq
    refine ⟨‖ψ‖ * ‖ψ‖,fun n => ?_⟩
    rw [h.connected_excite,mul_assoc,mul_comm ‖ψ‖ (q^n)]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b n).2 (norm_nonneg _))
  intro d
  have fix : later (one : Half G) = one := rfl
  exact fun ψ o => ReflectionGap.gap h.dense h.step h.symm h.unit fix hq (h.decay d) ψ o

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
/-- With a gap the spectrum of T is 1 together with a part of the disc of radius q. -/
theorem spectrum_gap (h : Realizes P vec T) {q : ℝ} (hq : 0 ≤ q)
    (d : ∀ F, ∃ C : ℝ, ∀ n, ‖connected P F n‖ ≤ C * q^n) :
    spectrum ℂ T ⊆ {1} ∪ Metric.closedBall 0 q := by
  have fix : later (one : Half G) = one := rfl
  exact ReflectionGap.spectrum_gap h.dense h.step h.symm h.unit fix hq (h.decay d)

end Realizes

end
end
end Theory.WilsonVacuum
