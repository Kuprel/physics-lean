import math.WilsonCharges

/-!
# Charges in another representation

Let P be an infinite-volume limit of the Wilson theory whose action uses the representation ρ of
R. Let S be any other unitary representation of the gauge group. An observable A with static
charges of S has the correlation `corr P A n` with itself n steps later. Its quadratic form is not
negative (`Limit.charged_form`), because the reflections do not use the charges. So the Wilson
loops of S (`mean S P`) are log-convex in each side (`Limit.loops_form`), and they do not depend on
the place and the plane (`Limit.loops_any`).
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G : Type} [Group G]

theorem line_path (x : Cell → G) (v : Axis → ℤ) (n : ℕ) :
    line x (v + n • unit 0) = line x v * path 0 v n x := by
  induction n with
  | zero => simp [path]
  | succ n ih => rw [succ_nsmul,← add_assoc,line_step,ih,path,mul_assoc]

/-- The later slices of the axial configuration are carried slices, in one gauge. -/
theorem shift_axial (x : Cell → G) (a : Axis → ℤ) (n : ℕ) :
    shift (a + n • unit 0) (axial x) =
      regauge (fun v => line x (v + a)) (carry n (shift a x)) := by
  have s : shift (n • unit 0) (shift a x) = shift (a + n • unit 0) x := by
    rw [shift_shift,add_comm]
  rw [axial,shift_regauge,carry,s,regauge_regauge]
  congr 1
  funext v
  rw [path_shift,← line_path,add_assoc]

omit [Group G] in
/-- The folded slice i+1 is the slice -i. -/
theorem fold_slice (z : Cell → G) (i : ℕ) {e : Cell} (h : e.1 0 = 0) :
    shift ((i+1) • unit 0) (fold z) e = shift (-(i • unit 0)) z e := by
  refine congrArg z (Prod.ext (funext fun b => ?_) rfl)
  by_cases k : b = 0
  · subst k
    simp only [opp,Function.update_self,Pi.add_apply,Pi.neg_apply,tick_self,h]
    push_cast
    ring
  simp only [opp,Function.update_of_ne k,Pi.add_apply,Pi.neg_apply,tick_ne _ k]
  ring

end

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] {R : Colour G N} {S : Colour G I}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix I I ℂ}

/-! ## Reflection positivity -/

theorem _root_.Theory.WilsonVacuum.Limit.charged_pairing (h : Limit R ν β P)
    (c : Charged S E p q A) (s u : ℕ) :
    ∫ x, ⟪A (carry u x),A (carry s (reflect x))⟫_ℝ ∂P = corr P A (s+u) := by
  have cu := carry_cont (G := G) u
  have cs := carry_cont (G := G) s
  have cr := reflect_cont (G := G)
  have ca := c.cont
  rw [← mean_real (h.translate (s • unit 0)) (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall (c.slide s u))

/-- Reflection in a time slice. -/
theorem _root_.Theory.WilsonVacuum.Limit.charged_even (h : Limit R ν β P)
    (k : Charged S E p q A) (c d : ℝ) (s : ℕ) :
    0 ≤ c^2 * corr P A (s+s) + 2*c*d * corr P A (s+s+1) + d^2 * corr P A (s+s+2) := by
  have hp := h.prob
  have cr := reflect_cont (G := G)
  have cc := carry_cont (G := G)
  have ca := k.cont
  have i (a b : ℕ) : Integrable (fun x => ⟪A (carry a x),A (carry b (reflect x))⟫_ℝ) P :=
    cont_int (by have := cc a; have := cc b; fun_prop)
  have e (x : Cell → G) : ⟪blend A c d s x,blend A c d s (reflect x)⟫_ℝ =
      c^2 * ⟪A (carry s x),A (carry s (reflect x))⟫_ℝ +
        c*d * ⟪A (carry s x),A (carry (s+1) (reflect x))⟫_ℝ +
        (c*d * ⟪A (carry (s+1) x),A (carry s (reflect x))⟫_ℝ +
        d^2 * ⟪A (carry (s+1) x),A (carry (s+1) (reflect x))⟫_ℝ) := by
    simp only [blend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have expand : ∫ x, ⟪blend A c d s x,blend A c d s (reflect x)⟫_ℝ ∂P =
      c^2 * corr P A (s+s) + 2*c*d * corr P A (s+s+1) + d^2 * corr P A (s+s+2) := by
    simp only [e]
    rw [four ((i _ _).const_mul _) ((i _ _).const_mul _) ((i _ _).const_mul _)
      ((i _ _).const_mul _)]
    simp only [integral_const_mul,h.charged_pairing k]
    rw [show s+1+s = s+s+1 by ring,show s+(s+1) = s+s+1 by ring,
      show s+1+(s+1) = s+s+2 by ring]
    ring
  rw [← expand]
  have cb := blend_cont k.cont c d s
  let b := stdOrthonormalBasis ℝ (Matrix I I ℂ)
  have t (x : Cell → G) : ⟪blend A c d s x,blend A c d s (reflect x)⟫_ℝ =
      ∑ i, ⟪blend A c d s (reflect x),b i⟫_ℝ * ⟪blend A c d s x,b i⟫_ℝ := by
    rw [real_inner_comm,← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (blend A c d s x)]
  simp only [t]
  rw [integral_finsetSum _ fun i _ => cont_int (by fun_prop)]
  refine Finset.sum_nonneg fun i _ => ?_
  refine h.reflective.positive (reach E s ∪ reach E (s+1))
    ⟨fun x => ⟪blend A c d s x,b i⟫_ℝ,by fun_prop⟩ (fun e he => ?_) fun x y l => ?_
  · rcases Finset.mem_union.mp he with a | a <;> exact (reach_time k.base a).1
  change ⟪c • A (carry s x) + d • A (carry (s+1) x),b i⟫_ℝ =
    ⟪c • A (carry s y) + d • A (carry (s+1) y),b i⟫_ℝ
  rw [k.uses (carry s x) (carry s y) fun e he =>
      carry_local (fun j hj => l j (Finset.mem_union_left _ hj)) he,
    k.uses (carry (s+1) x) (carry (s+1) y) fun e he =>
      carry_local (fun j hj => l j (Finset.mem_union_right _ hj)) he]

/-- The later slices and their mirror images in the axial gauge. -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_corr (h : Limit R ν β P) (cA : Continuous A)
    (base : ∀ e ∈ E, e.1 0 = 0) (uses : Sees E A)
    (pair : ∀ g x y, ⟪A (regauge g x),A (regauge g y)⟫_ℝ = ⟪A x,A y⟫_ℝ) (i j : ℕ) :
    ∫ z, ⟪ofMat (A (shift ((i+1) • unit 0) (fold z))),ofMat (A (shift ((j+1) • unit 0) z))⟫_ℝ
      ∂P.map axial = corr P A (i+j+1) := by
  have hp := h.prob
  have cc := carry_cont (G := G) (i+j+1)
  have cv := fold_cont (G := G)
  have cs (a : Axis → ℤ) := shift_cont (G := G) a
  have cA : Continuous fun x => ofMat (A x) := ofMat_cont.comp cA
  have c0 : Continuous fun z : Cell → G => ⟪ofMat (A (shift ((i+1) • unit 0) (fold z))),
      ofMat (A (shift ((j+1) • unit 0) z))⟫_ℝ :=
    (cA.comp ((cs _).comp cv)).inner (cA.comp (cs _))
  have c1 : Continuous fun x : Cell → G => ⟪ofMat (A (carry (i+j+1) x)),ofMat (A x)⟫_ℝ :=
    (cA.comp cc).inner cA
  rw [axial_mean c0]
  change _ = ∫ x, ⟪ofMat (A (carry (i+j+1) x)),ofMat (A x)⟫_ℝ ∂P
  rw [← mean_real (h.translate (-(i • unit 0))) c1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have a : A (shift ((i+1) • unit 0) (fold (axial x))) = A (shift (-(i • unit 0)) (axial x)) :=
    uses _ _ fun e he => fold_slice _ i (base e he)
  have s0 := shift_axial x (-(i • unit 0)) 0
  have s1 := shift_axial x (-(i • unit 0)) (i+j+1)
  rw [zero_smul,add_zero,carry_zero] at s0
  rw [show -(i • unit 0 : Axis → ℤ) + (i+j+1) • unit 0 = (j+1) • unit 0 by
    rw [show i+j+1 = i+(j+1) by ring,add_smul]
    abel] at s1
  rw [a,s0,s1,real_inner_comm]
  exact pair _ _ _

/-- Reflection halfway between two slices. -/
theorem _root_.Theory.WilsonVacuum.Limit.charged_odd [Nonempty N] (h : Limit R ν β P)
    (hb : 0 ≤ β) (k : Charged S E p q A) (c d : ℝ) (s : ℕ) :
    0 ≤ c^2 * corr P A (s+s+1) + 2*c*d * corr P A (s+s+1+1) + d^2 * corr P A (s+s+1+2) := by
  classical
  have hp := h.prob
  have cv := fold_cont (G := G)
  have cs (a : Axis → ℤ) := shift_cont (G := G) a
  have cA : Continuous fun x => ofMat (A x) := ofMat_cont.comp k.cont
  let F (n : ℕ) (z : Cell → G) : Frob I := ofMat (A (shift ((n+1) • unit 0) z))
  have cF (n : ℕ) : Continuous (F n) := cA.comp (cs _)
  have lF (n : ℕ) : Late (F n) := by
    refine ⟨E.image (moved ((n+1) • unit 0)),fun e he => ?_,fun x y l => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      refine ⟨(k.base i hi).2,?_⟩
      change 1 ≤ (i.1 + (n+1) • unit 0) 0
      rw [Pi.add_apply,tick_self,(k.base i hi).1]
      push_cast
      omega
    exact congrArg ofMat (k.uses _ _ fun e he => l _ (Finset.mem_image_of_mem _ he))
  have pos := h.late_pos hb (((cF s).const_smul c).add ((cF (s+1)).const_smul d))
    (((lF s).pair (lF (s+1))).map fun p => c • p.1 + d • p.2)
  have i (a b : ℕ) : Integrable (fun z => ⟪F a (fold z),F b z⟫_ℝ) (P.map axial) :=
    whole_int _ (((cF a).comp cv).inner (cF b))
  have e (z : Cell → G) : ⟪c • F s (fold z) + d • F (s+1) (fold z),c • F s z + d • F (s+1) z⟫_ℝ =
      c^2 * ⟪F s (fold z),F s z⟫_ℝ + c*d * ⟪F s (fold z),F (s+1) z⟫_ℝ +
        (c*d * ⟪F (s+1) (fold z),F s z⟫_ℝ + d^2 * ⟪F (s+1) (fold z),F (s+1) z⟫_ℝ) := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have g (a b : ℕ) : ∫ z, ⟪F a (fold z),F b z⟫_ℝ ∂P.map axial = corr P A (a+b+1) :=
    h.fold_corr k.cont (fun e he => (k.base e he).1) k.uses k.pair a b
  refine pos.trans_eq ?_
  change ∫ z, ⟪c • F s (fold z) + d • F (s+1) (fold z),c • F s z + d • F (s+1) z⟫_ℝ
    ∂P.map axial = _
  simp only [e]
  have i1 := (i s s).const_mul (c^2)
  have i2 := (i s (s+1)).const_mul (c*d)
  have i3 := (i (s+1) s).const_mul (c*d)
  have i4 := (i (s+1) (s+1)).const_mul (d^2)
  refine (integral_add (i1.add i2) (i3.add i4)).trans ?_
  refine (congrArg₂ (· + ·) (integral_add i1 i2) (integral_add i3 i4)).trans ?_
  simp only [integral_const_mul,g]
  rw [show s+(s+1)+1 = s+s+1+1 by ring,show s+1+s+1 = s+s+1+1 by ring,
    show s+1+(s+1)+1 = s+s+1+2 by ring]
  ring

/-- **Reflection positivity for static charges of any representation.** -/
theorem _root_.Theory.WilsonVacuum.Limit.charged_form [Nonempty N] (h : Limit R ν β P)
    (hb : 0 ≤ β) (k : Charged S E p q A) : Form (corr P A) := by
  intro c d n
  rcases Nat.even_or_odd' n with ⟨s,rfl | rfl⟩
  · rw [two_mul]
    exact h.charged_even k c d s
  rw [two_mul]
  exact h.charged_odd hb k c d s

/-! ## Wilson loops -/

omit [Fintype N] [DecidableEq N] in
omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] [CompactSpace G] [T2Space G] [Fintype I]
  [DecidableEq I] [SecondCountableTopology G] [IsTopologicalGroup G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem straight_twist (r n : ℕ) (x : Cell → G) :
    path 1 0 r (carry n x) * (path 1 0 r x)⁻¹ = loop 0 1 0 r n x := by
  rw [carry,path_regauge,path_shift,loop,zero_add]

variable (S) in
/-- The mean of a loop does not depend on its place and its plane. -/
theorem _root_.Theory.WilsonVacuum.Limit.loops_any (h : Limit R ν β P) {a j : Axis} (k : j ≠ a)
    (y : Axis → ℤ) (r T : ℕ) : ∫ x, S.trace (loop a j y r T x) ∂P = mean S P r T := by
  obtain ⟨σ,s0,s1⟩ := axes k
  have m := mean_real (h.translate y) (loop_trace_cont (R := S) a j 0 r T)
  have t := mean_real (h.turn σ) (loop_trace_cont (R := S) 0 1 0 r T)
  simp only [loop_shift,zero_add] at m
  simp only [loop_turn,s0,s1] at t
  rw [m,mean,← t]
  rfl

variable (S) in
theorem _root_.Theory.WilsonVacuum.Limit.loops_symm (h : Limit R ν β P) (r T : ℕ) :
    mean S P r T = mean S P T r := by
  rw [← h.loops_any S (a := 1) (j := 0) axis10.symm 0 r T,mean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [loop_flip,S.inverse]

variable [Nonempty I]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] in
variable (S) in
/-- The mean loop is the correlation of the straight line. -/
theorem _root_.Theory.WilsonVacuum.Limit.loops_corr (r n : ℕ) :
    corr P (straight S r) n = Fintype.card I * mean S P r n := by
  rw [corr,mean,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [straight,straight,hol_straight,hol_straight,rho_inner,← S.inverse (loop 0 1 0 r n x),
    ← straight_twist,mul_inv_rev,inv_inv]

variable (S) in
/-- **The mean loops of any representation are log-convex.** -/
theorem _root_.Theory.WilsonVacuum.Limit.loops_form [Nonempty N] (h : Limit R ν β P)
    (hb : 0 ≤ β) (r : ℕ) : Form (mean S P r) := by
  have n0 : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨E,k⟩ := straight_own (R := S) r
  intro c d n
  have a := h.charged_form hb k c d n
  simp only [Limit.loops_corr S] at a
  refine nonneg_of_mul_nonneg_right (a.trans_eq ?_) n0
  ring

omit [T2Space G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
variable (S) in
theorem _root_.Theory.WilsonVacuum.Limit.loops_le (h : Limit R ν β P) (r n : ℕ) :
    mean S P r n ≤ 1 := by
  have hp := h.prob
  have a : mean S P r n ≤ ∫ _, (1:ℝ) ∂P := integral_mono
    (cont_int (loop_trace_cont 0 1 0 r n)) (integrable_const _)
    fun x => (le_abs_self _).trans (S.bound _)
  simpa using a

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
variable (S) in
theorem _root_.Theory.WilsonVacuum.Limit.loops_zero (h : Limit R ν β P) (r : ℕ) :
    mean S P r 0 = 1 := by
  have hp := h.prob
  have e (x : Cell → G) : loop 0 1 0 r 0 x = 1 := by simp [loop,path]
  simp only [mean,e,S.identity]
  simp

variable (S) in
/-- Larger loops have smaller means. -/
theorem _root_.Theory.WilsonVacuum.Limit.loops_anti [Nonempty N] (h : Limit R ν β P)
    (hb : 0 ≤ β) (r : ℕ) : Antitone (mean S P r) :=
  (h.loops_form S hb r).antitone (h.loops_le S r)

end

end
end Theory.WilsonScreening
