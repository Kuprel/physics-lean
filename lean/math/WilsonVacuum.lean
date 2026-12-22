import math.WilsonInfinite
import math.WilsonMirror
import math.ReflectionGap

/-!
# The vacuum and the mass gap of strongly coupled lattice Yang–Mills theory

The infinite-volume Wilson state on ℤ⁴ is invariant under time shifts and time
reflection, and it is reflection positive. Local observables of the half space
of nonnegative times therefore give a Hilbert space, a vacuum and a self-adjoint
transfer operator T for one time step.

For 0 ≤ β ≤ 1/1152 the operator T has norm at most 1/2 on the orthogonal
complement of the vacuum. So the vacuum is unique and the mass gap is at least
log 2 in units of the inverse lattice spacing. The lattice spacing is fixed. No
continuum limit is taken, and the bound says nothing about larger β.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## Time reflection on ℤ⁴ -/

/-- The link read by the reflected configuration at e. -/
def flip (e : Cell) : Cell :=
  (Function.update e.1 0 (if e.2 = 0 then -(e.1 0) - 1 else -(e.1 0)),e.2)

/-- Reversal of the time axis. Time links are inverted. -/
def reflect {G : Type} [Group G] (x : Cell → G) : Cell → G :=
  fun e => if e.2 = 0 then (x (flip e))⁻¹ else x (flip e)

theorem flip_flip (e : Cell) : flip (flip e) = e := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h
    simp only [flip,Function.update_self]
    split_ifs <;> omega
  simp [flip,h]

theorem flip_shift (e : Cell) (n : ℤ) :
    flip (e.1 + Pi.single 0 n,e.2) = ((flip e).1 + Pi.single 0 (-n),e.2) := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h
    simp only [flip,Function.update_self,Pi.add_apply,Pi.single_eq_same]
    split_ifs <;> omega
  simp [flip,h]

theorem wrap_flip (L : ℕ) (e : Cell) : WilsonMirror.origin (wrap L e) = wrap L (flip e) := by
  refine Prod.ext (funext fun a => ?_) rfl
  by_cases h : a = 0
  · subst h
    simp only [WilsonMirror.origin,wrap,flip,Function.update_self]
    change (if e.2 = 0 then _ else _) = _
    split_ifs <;> push_cast <;> rfl
  simp [WilsonMirror.origin,wrap,flip,h]

section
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

/-! ## Symmetry and positivity of the state -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
include hb hs

/-- A continuous map which preserves the mean of every continuous observable preserves the state. -/
theorem preserve {m : (Cell → G) → Cell → G} (hm : Continuous m)
    (h : ∀ f : C(Cell → G,ℝ), ∫ x, f (m x) ∂state R ν β = ∫ x, f x ∂state R ν β) :
    MeasurePreserving m (state R ν β) (state R ν β) := by
  have p := state_prob R ν hb hs
  have := Measure.isProbabilityMeasure_map (μ := state R ν β) hm.measurable.aemeasurable
  refine ⟨hm.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hm.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h f.toContinuousMap

theorem shift_law (a : Axis → ℤ) :
    MeasurePreserving (shift a) (state R ν β) (state R ν β) :=
  preserve R ν hb hs (shift_cont a) (shift_state R ν hb hs a)

theorem reflect_law : MeasurePreserving reflect (state R ν β) (state R ν β) := by
  refine preserve R ν hb hs reflect_cont fun f => ?_
  refine tendsto_nhds_unique (state_tendsto R ν hb hs (f.comp ⟨reflect,reflect_cont⟩))
    ((state_tendsto R ν hb hs f).congr fun n => ?_)
  have k := WilsonMirror.mirror_law (L := n+1) R ν β
  have i := integral_map (μ := law R ν (n+1) β) k.measurable.aemeasurable
    (f := fun x => f (unroll (n+1) x)) (f.continuous.comp (unroll_cont _)).aestronglyMeasurable
  rw [k.map_eq] at i
  rw [i]
  simp only [unroll_mirror]
  rfl

omit hb hs in
theorem mean_comp {m : (Cell → G) → Cell → G}
    (h : MeasurePreserving m (state R ν β) (state R ν β)) (f : C(Cell → G,ℂ)) :
    ∫ x, f (m x) ∂state R ν β = ∫ x, f x ∂state R ν β := by
  rw [← integral_map h.measurable.aemeasurable f.continuous.aestronglyMeasurable,h.map_eq]

/-- Reflection positivity in infinite volume, for a real observable of the half space. -/
theorem positive {s : Finset Cell} (up : ∀ e ∈ s, 0 ≤ e.1 0) {F : C(Cell → G,ℝ)}
    (hF : Uses s F) : 0 ≤ ∫ x, F (reflect x) * F x ∂state R ν β := by
  have t := (state_tendsto R ν hb hs (F.comp ⟨reflect,reflect_cont⟩ * F)).comp
    (tendsto_atTop_mono (fun k : ℕ => show k ≤ 2*k+1 by omega) tendsto_id)
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop (s.sup size)] with k hk
  have h := WilsonMirror.positive (L := 2*k+1+1) R ν (H := k+1) (by omega) (by omega) β
    (F.comp (unrollMap (2*k+1+1))) (fun x y q => hF _ _ fun e he => q _ ?_)
  · refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    change F (unroll _ (WilsonMirror.mirror x)) * _ = _
    rw [unroll_mirror]
    rfl
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (up e he)
  have b : t ≤ k := by
    have a := (coord_le e 0).trans ((Finset.le_sup (f := size) he).trans hk)
    rwa [ht,Int.natAbs_natCast] at a
  have v : ((wrap (2*k+1+1) e).1 0).val = t := by
    change ((e.1 0 : ℤ) : ZMod (2*k+1+1)).val = t
    rw [ht,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]
  unfold WilsonMirror.upper
  rw [v]
  split_ifs <;> omega

omit hb hs in
theorem cont_int [IsProbabilityMeasure (state R ν β)] {f : (Cell → G) → ℂ} (h : Continuous f) :
    Integrable f (state R ν β) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exponential clustering in time for complex local observables. -/
theorem cluster_complex {s t : Finset Cell} {F E : C(Cell → G,ℂ)}
    (hF : ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y)
    (hE : ∀ x y, (∀ e ∈ t, x e = y e) → E x = E y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖∫ x, conj (F x) * E (shift (Pi.single 0 (n:ℤ)) x) ∂state R ν β -
        (∫ x, conj (F x) ∂state R ν β) * ∫ x, E x ∂state R ν β‖ ≤ C * (1/2 : ℝ)^n := by
  have p := state_prob R ν hb hs
  let re (f : C(Cell → G,ℂ)) : C(Cell → G,ℝ) := ⟨fun x => (f x).re,by fun_prop⟩
  let im (f : C(Cell → G,ℂ)) : C(Cell → G,ℝ) := ⟨fun x => (f x).im,by fun_prop⟩
  obtain ⟨a,ha,A⟩ := cluster R ν hb hs (s := s) (t := t) (F := re F) (f := re E)
    (fun x y h => congrArg Complex.re (hF x y h)) (fun x y h => congrArg Complex.re (hE x y h))
  obtain ⟨b,hb',B⟩ := cluster R ν hb hs (s := s) (t := t) (F := im F) (f := im E)
    (fun x y h => congrArg Complex.im (hF x y h)) (fun x y h => congrArg Complex.im (hE x y h))
  obtain ⟨c,hc,C⟩ := cluster R ν hb hs (s := s) (t := t) (F := re F) (f := im E)
    (fun x y h => congrArg Complex.re (hF x y h)) (fun x y h => congrArg Complex.im (hE x y h))
  obtain ⟨d,hd,D⟩ := cluster R ν hb hs (s := s) (t := t) (F := im F) (f := re E)
    (fun x y h => congrArg Complex.im (hF x y h)) (fun x y h => congrArg Complex.re (hE x y h))
  refine ⟨a+b+c+d,by positivity,fun n => ?_⟩
  have A := abs_le.mp (A n)
  have B := abs_le.mp (B n)
  have C := abs_le.mp (C n)
  have D := abs_le.mp (D n)
  have sc := shift_cont (G := G) (Pi.single 0 (n:ℤ))
  have cr (f : C(Cell → G,ℂ)) : ∫ x, f x ∂state R ν β =
      ⟨∫ x, (f x).re ∂state R ν β,∫ x, (f x).im ∂state R ν β⟩ := by
    have i := cont_int (β := β) R ν f.continuous
    exact Complex.ext (integral_re i).symm (integral_im i).symm
  have ri {f : (Cell → G) → ℝ} (h : Continuous f) : Integrable f (state R ν β) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have x := cr ⟨fun x => conj (F x) * E (shift (Pi.single 0 (n:ℤ)) x),by fun_prop⟩
  have y := cr ⟨fun x => conj (F x),by fun_prop⟩
  have z := cr E
  simp only [ContinuousMap.coe_mk,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    neg_mul,sub_neg_eq_add,integral_neg] at x y
  rw [integral_add (ri (by fun_prop)) (ri (by fun_prop)),
    integral_add (ri (by fun_prop)) (ri (by fun_prop)),integral_neg] at x
  rw [x,y,z]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  simp only [re,im,ContinuousMap.coe_mk] at A B C D
  have u := (abs_le (a := (∫ x, (F x).re * (E (shift (Pi.single 0 (n:ℤ)) x)).re ∂state R ν β) +
      (∫ x, (F x).im * (E (shift (Pi.single 0 (n:ℤ)) x)).im ∂state R ν β) -
      ((∫ x, (F x).re ∂state R ν β) * (∫ x, (E x).re ∂state R ν β) -
        -(∫ x, (F x).im ∂state R ν β) * ∫ x, (E x).im ∂state R ν β))
    (b := (a+b) * (1/2 : ℝ)^n)).mpr
    ⟨by linarith only [A.1,B.1],by linarith only [A.2,B.2]⟩
  have v := (abs_le (a := (∫ x, (F x).re * (E (shift (Pi.single 0 (n:ℤ)) x)).im ∂state R ν β) +
      -(∫ x, (F x).im * (E (shift (Pi.single 0 (n:ℤ)) x)).re ∂state R ν β) -
      ((∫ x, (F x).re ∂state R ν β) * (∫ x, (E x).im ∂state R ν β) +
        -(∫ x, (F x).im ∂state R ν β) * ∫ x, (E x).re ∂state R ν β))
    (b := (c+d) * (1/2 : ℝ)^n)).mpr
    ⟨by linarith only [C.1,D.2],by linarith only [C.2,D.1]⟩
  linarith only [u,v]

/-! ## Hilbert space, vacuum and transfer operator -/

/-- The reflected inner product on observables of the half space. -/
abbrev form : PreInnerProductSpace.Core ℂ (Half G) where
  inner F E := ∫ x, conj (F.1 (reflect x)) * E.1 x ∂state R ν β
  conj_inner_symm F E := by
    have c := reflect_cont (G := G)
    have k := mean_comp R ν (reflect_law R ν hb hs)
      ⟨fun x => conj (F.1 (reflect x)) * E.1 x,by fun_prop⟩
    simp only [ContinuousMap.coe_mk,reflect_reflect] at k
    change conj (∫ x, conj (E.1 (reflect x)) * F.1 x ∂state R ν β) = _
    rw [← k,← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul,Complex.conj_conj,mul_comm]
  re_inner_nonneg F := by
    have p := state_prob R ν hb hs
    have c := reflect_cont (G := G)
    obtain ⟨s,up,h⟩ := F.2
    have a := positive R ν hb hs up (F := ⟨fun x => (F.1 x).re,by fun_prop⟩)
      (fun x y q => congrArg Complex.re (h x y q))
    have b := positive R ν hb hs up (F := ⟨fun x => (F.1 x).im,by fun_prop⟩)
      (fun x y q => congrArg Complex.im (h x y q))
    have ri {f : (Cell → G) → ℝ} (h : Continuous f) : Integrable f (state R ν β) :=
      h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (add_nonneg a b).trans_eq ?_
    simp only [ContinuousMap.coe_mk]
    rw [← integral_add (ri (by fun_prop)) (ri (by fun_prop))]
    refine Eq.trans ?_ (integral_re (cont_int (β := β) R ν
      (f := fun x => conj (F.1 (reflect x)) * F.1 x) (by fun_prop)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  add_left F E K := by
    have p := state_prob R ν hb hs
    have c := reflect_cont (G := G)
    refine Eq.trans ?_ (integral_add (cont_int (β := β) R ν
      (f := fun x => conj (F.1 (reflect x)) * K.1 x) (by fun_prop)) (cont_int R ν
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
theorem later_symm (F E : Half G) :
    (form R ν hb hs).inner (later F) E = (form R ν hb hs).inner F (later E) := by
  have c := reflect_cont (G := G)
  have d (a : Axis → ℤ) := shift_cont (G := G) a
  have k := mean_comp R ν (shift_law R ν hb hs (Pi.single 0 (-1)))
    ⟨fun x => conj (F.1 (reflect x)) * E.1 (shift (Pi.single 0 1) x),by fun_prop⟩
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) k
  have z : shift (Pi.single 0 1) (shift (Pi.single 0 (-1)) x) = x := by
    funext e
    simp [shift,add_assoc,← Pi.single_add]
  simp only [ContinuousMap.coe_mk,later_apply,shift_reflect,z]

/-- Connected correlations of one observable with its later copies. -/
theorem later_decay (F : Half G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ‖(form R ν hb hs).inner F ((later^n) F) -
      (form R ν hb hs).inner F one * (form R ν hb hs).inner one F‖ ≤ C * (1/2 : ℝ)^n := by
  classical
  obtain ⟨s,_,h⟩ := F.2
  obtain ⟨C,hC,k⟩ := cluster_complex R ν hb hs (s := s.image flip) (t := s)
    (F := F.1.comp ⟨reflect,reflect_cont⟩) (E := F.1) (fun x y q => h _ _ fun e he => by
      have w := q _ (Finset.mem_image_of_mem flip he)
      change (if e.2 = 0 then _ else _) = if e.2 = 0 then _ else _
      rw [w]) h
  refine ⟨C,hC,fun n => (le_of_eq ?_).trans (k n)⟩
  congr 2
  · exact integral_congr_ae (Eventually.of_forall fun x => by simp only [later_pow]; rfl)
  · congr 1
    · exact integral_congr_ae (Eventually.of_forall fun x => mul_one _)
    · exact integral_congr_ae (Eventually.of_forall fun x => by simp [one])

omit hb hs in
/-- A nonnegative function of one link has a mean comparable with its Haar mean. -/
theorem link_mean (hb : 0 ≤ β) (hs : β ≤ 1/1152) (e : Cell) (φ : C(G,ℝ)) (h : ∀ g, 0 ≤ φ g) :
    95/96 * ∫ g, φ g ∂ν ≤ ∫ x, φ (x e) ∂state R ν β := by
  have p := state_prob R ν hb hs
  let f : C(Cell → G,ℝ) := φ.comp ⟨fun x => x e,continuous_apply e⟩
  have a : ∀ x, 95/96 * ∫ g, φ g ∂ν ≤ heat R β ν e f x := by
    intro x
    have m := heat_mass R β ν e x
    have i := heat_int R β ν e x (f := fun _ => 1) continuous_const
    simp only [mul_one] at i
    have fi : Integrable (fun g => φ g) ν :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have u : ∫ g, bond R β e (Function.update x e g) ∂ν ≤ 1 :=
      (integral_mono i (integrable_const 1) fun g => (bond_range R hb hs e _).2).trans_eq (by simp)
    have l : 95/96 * ∫ g, φ g ∂ν ≤
        ∫ g, bond R β e (Function.update x e g) * f (Function.update x e g) ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (fi.const_mul _) (heat_int R β ν e x f.continuous) fun g => ?_
      change _ ≤ _ * φ (Function.update x e g e)
      rw [Function.update_self]
      exact mul_le_mul_of_nonneg_right (bond_range R hb hs e _).1 (h g)
    have z : 0 ≤ 95/96 * ∫ g, φ g ∂ν := mul_nonneg (by norm_num) (integral_nonneg h)
    rw [heat_apply,le_div_iff₀ m]
    exact (mul_le_of_le_one_right z u).trans l
  have k := state_gibbs R ν hb hs e f
  change _ ≤ ∫ x, f x ∂state R ν β
  rw [k]
  have c := integral_mono (μ := state R ν β) (integrable_const (95/96 * ∫ g, φ g ∂ν))
    (obs_integrable (state R ν β) (heat R β ν e f)) a
  simpa using c

/-- The Hilbert space is not only the vacuum. A spatial link at time zero gives an
observable with mean zero and positive norm. -/
theorem excited [Nontrivial G] : ∃ F : Half G, (form R ν hb hs).inner one F = 0 ∧
    0 < ((form R ν hb hs).inner F F).re := by
  have p := state_prob R ν hb hs
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨φ,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := (1:G)))
    (isClosed_singleton (x := g)) (Set.disjoint_singleton.mpr hg.symm)
  let e : Cell := (0,1)
  let c := ∫ x, φ (x e) ∂state R ν β
  let ψ : C(G,ℝ) := ⟨fun g => (φ g - c)^2,by fun_prop⟩
  have pos : 0 < ∫ g, ψ g ∂ν := by
    have a : ψ 1 ≠ 0 ∨ ψ g ≠ 0 := by
      by_contra! q
      have u : φ 1 - c = 0 := pow_eq_zero_iff two_ne_zero |>.mp q.1
      have v : φ g - c = 0 := pow_eq_zero_iff two_ne_zero |>.mp q.2
      rw [h0 rfl,Pi.zero_apply] at u
      rw [h1 rfl,Pi.one_apply] at v
      linarith only [u,v]
    rcases a with a|a <;>
    exact ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun g => sq_nonneg _) a
  let F : Half G := ⟨⟨fun x => ((φ (x e) - c : ℝ) : ℂ),by fun_prop⟩,{e},by simp [e],
    fun x y q => by simp only [ContinuousMap.coe_mk,q e (Finset.mem_singleton_self e)]⟩
  have fe : flip e = e := by
    refine Prod.ext (funext fun a => ?_) rfl
    by_cases h : a = 0
    · subst h
      simp [flip,e]
    simp [flip,e]
  have re (x : Cell → G) : reflect x e = x e := by
    change (if (1 : Axis) = 0 then _ else _) = _
    rw [if_neg one_ne_zero,fe]
  have ri {f : (Cell → G) → ℝ} (h : Continuous f) : Integrable f (state R ν β) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨F,?_,?_⟩
  · change ∫ x, conj (1:ℂ) * ((φ (x e) - c : ℝ) : ℂ) ∂state R ν β = 0
    simp only [map_one,one_mul]
    rw [integral_complex_ofReal,integral_sub (ri (by fun_prop)) (integrable_const c)]
    simp [c]
  have k : (form R ν hb hs).inner F F = ((∫ x, ψ (x e) ∂state R ν β : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj ((φ (reflect x e) - c : ℝ) : ℂ) * ((φ (x e) - c : ℝ) : ℂ) = _
    rw [re,Complex.conj_ofReal,← Complex.ofReal_mul,← sq]
    rfl
  rw [k,Complex.ofReal_re]
  exact (mul_pos (by norm_num) pos).trans_le (link_mean R ν hb hs e ψ fun g => sq_nonneg _)

/-- **Mass gap of the strongly coupled Wilson theory in infinite volume.** The local
observables of the half space form a dense part of a Hilbert space with the reflected
inner product. One time step is a self-adjoint contraction T, the constant observable
is a unit vector fixed by T, and T has norm at most 1/2 on its orthogonal complement.
If G is not trivial, that complement is not zero. -/
theorem mass_gap :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : Half G →ₗ[ℂ] H) (T : H →L[ℂ] H),
      DenseRange vec ∧
      (∀ F E, ⟪vec F,vec E⟫_ℂ = ∫ x, conj (F.1 (reflect x)) * E.1 x ∂state R ν β) ∧
      (∀ F, T (vec F) = vec (later F)) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ 1 ∧ ‖vec one‖ = 1 ∧ T (vec one) = vec one ∧
      (∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 1/2 * ‖ψ‖) ∧
      spectrum ℂ T ⊆ {1} ∪ Metric.closedBall 0 (1/2) ∧
      (Nontrivial G → ∃ ψ, ψ ≠ 0 ∧ ⟪vec one,ψ⟫_ℂ = 0) := by
  have p := state_prob R ν hb hs
  obtain ⟨H,_,_,_,j,hj,e⟩ := ReflectionGap.realize (form R ν hb hs)
  have dec (F : Half G) : ∃ C : ℝ, ∀ n : ℕ,
      ‖⟪j F,j ((later^n) F)⟫_ℂ - ⟪j F,j one⟫_ℂ * ⟪j one,j F⟫_ℂ‖ ≤ C * (1/2 : ℝ)^n := by
    obtain ⟨C,_,h⟩ := later_decay R ν hb hs F
    exact ⟨C,fun n => by simpa only [e] using h n⟩
  have orbit (F : Half G) : ∃ b : ℝ, ∀ n : ℕ, ‖⟪j F,j ((later^n) F)⟫_ℂ‖ ≤ b := by
    obtain ⟨C,hC,h⟩ := later_decay R ν hb hs F
    refine ⟨C + ‖⟪j F,j one⟫_ℂ * ⟪j one,j F⟫_ℂ‖,fun n => ?_⟩
    have a := h n
    simp only [← e] at a
    have b : C * (1/2 : ℝ)^n ≤ C :=
      mul_le_of_le_one_right hC (pow_le_one₀ (by norm_num) (by norm_num))
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (a.trans b) _)
  have sym (F E : Half G) : ⟪j (later F),j E⟫_ℂ = ⟪j F,j (later E)⟫_ℂ := by
    rw [e,e]
    exact later_symm R ν hb hs F E
  obtain ⟨T,step,self,norm⟩ := ReflectionGap.transfer hj sym orbit
  have unit : ‖j one‖ = 1 := by
    have a : ⟪j one,j one⟫_ℂ = 1 := by
      rw [e]
      change ∫ _, conj (1:ℂ) * 1 ∂state R ν β = 1
      simp
    have b := inner_self_eq_norm_sq (𝕜 := ℂ) (j one)
    rw [a] at b
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (b.symm.trans (by simp))
  have fix : later (one : Half G) = one := rfl
  refine ⟨H,_,_,_,j,T,hj,e,step,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self,norm,unit,by rw [step,fix],
    ReflectionGap.gap hj step self unit fix (by norm_num) dec,
    ReflectionGap.spectrum_gap hj step self unit fix (by norm_num) dec,fun _ => ?_⟩
  obtain ⟨F,o,a⟩ := excited R ν hb hs
  refine ⟨j F,fun z => ?_,by rw [e,o]⟩
  rw [← e,z,inner_zero_left,Complex.zero_re] at a
  exact a.false

end
end
end Theory.WilsonVacuum
