import math.WilsonLayer
import math.WilsonMoves

/-!
# Vectors which one time step sends to zero

Let T be one step in time in an infinite-volume limit with β > 0, and let T ψ = 0. Take a
finite set S of spatial links at time 1. The plaquettes below them join the time slices 0
and 1. Their weight may be replaced by any single term of its exponential series
(`math.WilsonLayer`), and the resulting form on observables is bounded by a multiple of
⟨F, T F⟩ (`Limit.layer`). By the Cauchy–Schwarz inequality ψ is then orthogonal to the state
of every observable at times later than zero, multiplied by such a term (`Realizes.null`).

`math.WilsonKernel` lets the order of the term grow.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonPair (wrapFace)
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-! ## The plaquette below a spatial link -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The product of the links around the plaquette below the link e. It starts one time step
before e. -/
def panel (e : Cell) (x : Cell → G) : G :=
  x (e.1 - unit 0,0) * x e * (x (e.1 - unit 0 + unit e.2,0))⁻¹ * (x (e.1 - unit 0,e.2))⁻¹

/-- The plaquette below a spatial link. -/
def under (e : Cell) : (Axis → ℤ) × Plane :=
  (e.1 - unit 0,⟨(0,if e.2 = 0 then 1 else e.2),by
    by_cases h : e.2 = 0
    · simp [h]
    · simpa [h] using Fin.pos_of_ne_zero h⟩)

theorem under_face {e : Cell} (h : e.2 ≠ 0) (x : Cell → G) :
    (grid unit).face (under e) x = panel e x := by
  simp only [Sides.face,grid,under,ite_eq_right h,sub_add_cancel,panel,mul_assoc]

/-- The reflection which exchanges the times 0 and 1 inverts the time links between them. -/
theorem cross_time (x : Cell → G) {v : Axis → ℤ} (h : v 0 = 0) :
    reflect (shift (Pi.single 0 1) x) (v,0) = (x (v,0))⁻¹ := by
  simp only [reflect,shift,flip,ite_true]
  refine congrArg (fun w : Axis → ℤ => (x (w,0))⁻¹) (funext fun a => ?_)
  by_cases k : a = 0
  · subst k
    simp [h]
  simp [k]

/-- It exchanges the spatial links of the times 0 and 1. -/
theorem cross_space (x : Cell → G) {v w : Axis → ℤ} {j : Axis} (hj : j ≠ 0)
    (h : v 0 + w 0 = 1) (k : ∀ a, a ≠ 0 → v a = w a) :
    reflect (shift (Pi.single 0 1) x) (v,j) = x (w,j) := by
  simp only [reflect,shift,flip,ite_eq_right hj]
  refine congrArg (fun w : Axis → ℤ => x (w,j)) (funext fun a => ?_)
  by_cases l : a = 0
  · subst l
    simp only [Pi.add_apply,Function.update_self,Pi.single_eq_same]
    omega
  simp [l,k a l]

variable [TopologicalSpace G] {N : Type} [Fintype N] [DecidableEq N] (R : Colour G N)

/-- The reflection in the plane between the times 0 and 1 keeps the traces of the plaquettes
which are cut by it. -/
theorem panel_cross {e : Cell} (h : e.1 0 = 1) (hj : e.2 ≠ 0) (x : Cell → G) :
    R.trace (panel e (reflect (shift (Pi.single 0 1) x))) = R.trace (panel e x) := by
  have u : (e.1 - unit 0) 0 = 0 := by simp [unit,h]
  have w : (e.1 - unit 0 + unit e.2) 0 = 0 := by simp [unit,h,hj.symm]
  have a := cross_time x u
  have b : reflect (shift (Pi.single 0 1) x) e = x (e.1 - unit 0,e.2) :=
    cross_space x (v := e.1) hj (by rw [h,u]; rfl) fun a ha => by simp [unit,ha]
  have c := cross_time x w
  have d : reflect (shift (Pi.single 0 1) x) (e.1 - unit 0,e.2) = x e :=
    cross_space x (w := e.1) hj (by rw [h,u]; rfl) fun a ha => by simp [unit,ha]
  simp only [panel,a,b,c,d]
  rw [← R.inverse (x (e.1 - unit 0,0) * _ * _ * _)]
  simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [R.cyclic]
  simp only [mul_assoc]

/-- One plus the sum of 1 + Re tr / N over the plaquettes below the links of S. -/
def stack (S : Finset Cell) (x : Cell → G) : ℝ := 1 + ∑ e ∈ S, (1 + R.trace (panel e x))

theorem stack_cross {S : Finset Cell} (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0) (x : Cell → G) :
    stack R S (reflect (shift (Pi.single 0 1) x)) = stack R S x :=
  congrArg (1 + ·) (Finset.sum_congr rfl fun e he => by
    rw [panel_cross R (hS e he).1 (hS e he).2])

theorem panel_cont [IsTopologicalGroup G] (e : Cell) : Continuous (panel (G := G) e) := by
  unfold panel
  fun_prop

theorem stack_cont [IsTopologicalGroup G] (S : Finset Cell) : Continuous (stack R S) :=
  continuous_const.add (continuous_finsetSum _ fun e _ =>
    continuous_const.add (R.cont_trace.comp (panel_cont e)))

/-- The n-th power of `stack`, with the weight of these plaquettes divided out. -/
def summand [IsTopologicalGroup G] (β : ℝ) (S : Finset Cell) (n : ℕ) : C(Cell → G,ℝ) :=
  ⟨fun x => stack R S x ^ n * Real.exp (-β * stack R S x),by
    have := stack_cont R S
    fun_prop⟩

/-- On a large torus these are the plaquettes cut by the plane between two time slices. -/
theorem align_unroll (k : ℕ) {S : Finset Cell} (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0)
    (near : ∀ e ∈ S, size (e.1 - unit 0,e.2) ≤ k) (x : Link (2*k+1+1) → G) :
    WilsonMidplane.align R (S.image fun e => wrapFace (2*k+1+1) (under e)) x =
      stack R S (unroll (2*k+1+1) x) := by
  classical
  unfold WilsonMidplane.align stack
  rw [Finset.sum_image]
  · refine congrArg (1 + ·) (Finset.sum_congr rfl fun e he => ?_)
    rw [← under_face (hS e he).2,← face_unroll]
    rfl
  intro e he i hi q
  have a := congrArg (fun p : Site (2*k+1+1) × Plane => ((p.1,p.2.val.2) : Link (2*k+1+1))) q
  have b (j : Cell) (hj : j ∈ S) : ((wrapFace (2*k+1+1) (under j)).1,
      (wrapFace (2*k+1+1) (under j)).2.val.2) = wrap (2*k+1+1) (j.1 - unit 0,j.2) :=
    Prod.ext rfl (ite_eq_right (hS j hj).2)
  change ((wrapFace (2*k+1+1) (under e)).1,(wrapFace (2*k+1+1) (under e)).2.val.2) =
    ((wrapFace (2*k+1+1) (under i)).1,(wrapFace (2*k+1+1) (under i)).2.val.2) at a
  rw [b e he,b i hi] at a
  have c := congrArg closest a
  rw [closest_wrap k (near e he),closest_wrap k (near i hi)] at c
  exact Prod.ext (sub_left_injective (Prod.mk.inj c).1) (Prod.mk.inj c).2

end

/-! ## One term of the series in infinite volume -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {S : Finset Cell}

/-- **One term of the series for the plaquettes below S.** For an observable F of the half
space the form with this weight is nonnegative, and βⁿ/n! times it is at most ⟨F, T F⟩. -/
theorem Limit.layer (h : Limit R ν β P) (hb : 0 ≤ β) (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0) (n : ℕ)
    {s : Finset Cell} {F : C(Cell → G,ℝ)} (up : ∀ e ∈ s, 0 ≤ e.1 0) (hF : Uses s F) :
    0 ≤ ∫ x, F (reflect x) * F (shift (Pi.single 0 1) x) * summand R β S n x ∂P ∧
      β^n / (Nat.factorial n : ℝ) *
          ∫ x, F (reflect x) * F (shift (Pi.single 0 1) x) * summand R β S n x ∂P ≤
        ∫ x, F (reflect x) * F (shift (Pi.single 0 1) x) ∂P := by
  classical
  obtain ⟨l,nb,hl,t⟩ := h.tends
  let u : Axis → ℤ := Pi.single 0 1
  let E : C(Cell → G,ℝ) := F.comp ⟨reflect,reflect_cont⟩ * F.comp (shiftMap u)
  have key : ∀ᶠ k in l, 0 ≤ ∫ x, (E * summand R β S n) x ∂torus R ν β (2*k+1) ∧
      β^n / (Nat.factorial n : ℝ) * ∫ x, (E * summand R β S n) x ∂torus R ν β (2*k+1) ≤
        ∫ x, E x ∂torus R ν β (2*k+1) := by
    filter_upwards [(eventually_ge_atTop (s.sup size + 1)).filter_mono hl,
      (eventually_ge_atTop (S.sup fun e => size (e.1 - unit 0,e.2))).filter_mono hl] with k hk hk'
    have near : ∀ e ∈ S, size (e.1 - unit 0,e.2) ≤ k := fun e he =>
      (Finset.le_sup (f := fun e : Cell => size (e.1 - unit 0,e.2)) he).trans hk'
    have cut : ∀ p ∈ S.image fun e => wrapFace (2*k+1+1) (under e), WilsonMidplane.Cut p := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      refine ⟨rfl,?_⟩
      have z : (e.1 - unit 0) 0 = 0 := by simp [unit,(hS e he).1]
      change ((((e.1 - unit 0) 0 : ℤ) : ZMod (2*k+1+1))).val = 0
      rw [z,Int.cast_zero,ZMod.val_zero]
    have w : wrapSite (2*k+1+1) u = side (2*k+1+1) 0 := by
      have a := wrap_add (2*k+1+1) 0 0
      have z : wrapSite (2*k+1+1) 0 = 0 := funext fun _ => Int.cast_zero
      rwa [z,zero_add,zero_add] at a
    have g := WilsonMidplane.layer (L := 2*k+1+1) R ν (H := k+1) (by omega) hb cut n
      ((F.comp (shiftMap u)).comp (unrollMap (2*k+1+1))) fun x y q =>
        hF _ _ fun i hi => q _ (by
          obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le (up i hi)
          have b : t + 1 ≤ k := by
            have a := (coord_le i 0).trans (Finset.le_sup (f := size) hi)
            rw [ht,Int.natAbs_natCast] at a
            omega
          have v : WilsonMirror.height (wrap (2*k+1+1) (i.1 + u,i.2)).1 = t+1 := by
            have a : (i.1 + u) 0 = ((t+1 : ℕ) : ℤ) := by simp [u,ht]
            change (((i.1 + u) 0 : ℤ) : ZMod (2*k+1+1)).val = t+1
            rw [a,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]
          unfold WilsonMidplane.Upper
          rw [v]
          split_ifs <;> omega)
    have e (x : Link (2*k+1+1) → G) : ((F.comp (shiftMap u)).comp (unrollMap (2*k+1+1)))
        (WilsonMidplane.midway x) * ((F.comp (shiftMap u)).comp (unrollMap (2*k+1+1))) x =
          E (unroll (2*k+1+1) x) := by
      change F (shift u (unroll _ (WilsonMidplane.midway x))) * F (shift u (unroll _ x)) =
        F (reflect (unroll _ x)) * F (shift u (unroll _ x))
      rw [shift_unroll u (WilsonMidplane.midway x),w,WilsonMidplane.midway_mirror,unroll_mirror]
    simp only [e,align_unroll R k hS near] at g
    rw [torus_integral,torus_integral]
    exact g
  exact ⟨ge_of_tendsto (t (E * summand R β S n)) (key.mono fun _ a => a.1),
    le_of_tendsto_of_tendsto ((t (E * summand R β S n)).const_mul _) (t E)
      (key.mono fun _ a => a.2)⟩

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] in
theorem summand_cross (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0) (n : ℕ) (x : Cell → G) :
    summand R β S n (reflect (shift (Pi.single 0 1) x)) = summand R β S n x := by
  change stack R S _ ^ n * Real.exp (-β * stack R S _) = _
  rw [stack_cross R hS]
  rfl

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] [T2Space G] [Nonempty N] in
/-- A real weight does not mix the real and imaginary parts. -/
theorem split_parts [IsProbabilityMeasure P] (F : Half G) (W : C(Cell → G,ℝ)) :
    (∫ x, conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) * (W x : ℂ) ∂P).re =
      ∫ x, (F.1 (reflect x)).re * (F.1 (shift (Pi.single 0 1) x)).re * W x ∂P +
        ∫ x, (F.1 (reflect x)).im * (F.1 (shift (Pi.single 0 1) x)).im * W x ∂P := by
  have c := reflect_cont (G := G)
  have d := shift_cont (G := G) (Pi.single 0 1)
  rw [← integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]
  refine (integral_re (cont_int (P := P)
    (f := fun x => conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) * (W x : ℂ))
    (by fun_prop))).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) * (W x : ℂ)).re = _
  rw [Complex.re_mul_ofReal]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The form of one term, for complex observables. -/
theorem Limit.layer_complex (h : Limit R ν β P) (hb : 0 ≤ β)
    (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0) (n : ℕ) (F : Half G) :
    0 ≤ (∫ x, conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) *
        (summand R β S n x : ℂ) ∂P).re ∧
      β^n / (Nat.factorial n : ℝ) * (∫ x, conj (F.1 (reflect x)) *
          F.1 (shift (Pi.single 0 1) x) * (summand R β S n x : ℂ) ∂P).re ≤
        (∫ x, conj (F.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) ∂P).re := by
  have := h.prob
  obtain ⟨s,up,u⟩ := F.2
  have a := h.layer hb hS n (F := ⟨fun x => (F.1 x).re,by fun_prop⟩) up
    fun x y q => congrArg Complex.re (u x y q)
  have b := h.layer hb hS n (F := ⟨fun x => (F.1 x).im,by fun_prop⟩) up
    fun x y q => congrArg Complex.im (u x y q)
  have e := split_parts (P := P) F 1
  simp only [one_apply,Complex.ofReal_one,mul_one] at e
  rw [split_parts F (summand R β S n),e,mul_add]
  exact ⟨add_nonneg a.1 b.1,add_le_add a.2 b.2⟩

/-- The form of one term, as a semi-inner product on the observables of the half space. -/
abbrev Limit.core (h : Limit R ν β P) (hb : 0 ≤ β) (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0)
    (n : ℕ) : PreInnerProductSpace.Core ℂ (Half G) where
  inner F E := ∫ x, conj (F.1 (reflect x)) * E.1 (shift (Pi.single 0 1) x) *
    (summand R β S n x : ℂ) ∂P
  conj_inner_symm F E := by
    have c := reflect_cont (G := G)
    have d := shift_cont (G := G) (Pi.single 0 1)
    have m : MeasurePreserving (fun x => reflect (shift (Pi.single 0 1) x)) P P :=
      h.reflective.reflected.comp (h.reflective.shifted 1)
    have k := mean_comp m ⟨fun x => conj (F.1 (reflect x)) *
      E.1 (shift (Pi.single 0 1) x) * (summand R β S n x : ℂ),by fun_prop⟩
    have z (x : Cell → G) :
        shift (Pi.single 0 1) (reflect (shift (Pi.single 0 1) x)) = reflect x := by
      rw [shift_reflect]
      refine congrArg reflect (funext fun e => ?_)
      simp [shift,add_assoc,← Pi.single_add]
    simp only [ContinuousMap.coe_mk,reflect_reflect,z,summand_cross hS] at k
    change conj (∫ x, conj (E.1 (reflect x)) * F.1 (shift (Pi.single 0 1) x) *
      (summand R β S n x : ℂ) ∂P) = _
    rw [← k,← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul,Complex.conj_conj,Complex.conj_ofReal]
    ring
  re_inner_nonneg F := (h.layer_complex hb hS n F).1
  add_left F E K := by
    have p := h.prob
    have c := reflect_cont (G := G)
    have d := shift_cont (G := G) (Pi.single 0 1)
    refine Eq.trans ?_ (integral_add (cont_int (P := P) (f := fun x => conj (F.1 (reflect x)) *
      K.1 (shift (Pi.single 0 1) x) * (summand R β S n x : ℂ)) (by fun_prop)) (cont_int
      (f := fun x => conj (E.1 (reflect x)) * K.1 (shift (Pi.single 0 1) x) *
        (summand R β S n x : ℂ)) (by fun_prop)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (F.1 _ + E.1 _) * _ * _ = _
    rw [map_add,add_mul,add_mul]
  smul_left F E c := by
    refine Eq.trans ?_ (integral_const_mul _ _)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (c * F.1 (reflect x)) * E.1 (shift (Pi.single 0 1) x) *
      (summand R β S n x : ℂ) = conj c * (conj (F.1 (reflect x)) *
        E.1 (shift (Pi.single 0 1) x) * (summand R β S n x : ℂ))
    rw [map_mul]
    ring

/-! ## Null vectors of the time step -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- **A null vector of the time step is orthogonal to every weighted later observable.** -/
theorem Realizes.null (r : Realizes P vec T) (h : Limit R ν β P) (hb : 0 < β)
    (hS : ∀ e ∈ S, e.1 0 = 1 ∧ e.2 ≠ 0) (n : ℕ) {ψ : H} (z : T ψ = 0) (F E : Half G)
    (hE : ∀ x, E.1 x = (summand R β S n x : ℂ) * F.1 (shift (Pi.single 0 1) x)) :
    ⟪ψ,vec E⟫_ℂ = 0 := by
  have := h.prob
  let B := h.core hb.le hS n
  let c : ℝ := β^n / (Nat.factorial n : ℝ)
  have hc : 0 < c := by positivity
  have form (K : Half G) : ⟪vec K,vec E⟫_ℂ = B.inner K F := by
    rw [r.pairing]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (K.1 (reflect x)) * E.1 x = _ * _ * _
    rw [hE]
    ring
  have bound (φ : H) : c * ‖⟪φ,vec E⟫_ℂ‖^2 ≤ (⟪φ,T φ⟫_ℂ).re * (B.inner F F).re :=
    r.dense.induction_on (p := fun φ => c * ‖⟪φ,vec E⟫_ℂ‖^2 ≤ (⟪φ,T φ⟫_ℂ).re * (B.inner F F).re)
      φ (isClosed_le (by fun_prop) (by fun_prop)) fun K => by
        have a := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (Half G) _ _ _ B K F
        have s : ‖B.inner F K‖ = ‖B.inner K F‖ := by
          rw [← B.conj_inner_symm K F,RCLike.norm_conj]
        change ‖B.inner K F‖ * ‖B.inner F K‖ ≤ (B.inner K K).re * (B.inner F F).re at a
        rw [s,← sq,← form] at a
        have b := (h.layer_complex hb.le hS n K).2
        rw [← r.step_mean] at b
        calc _ ≤ c * ((B.inner K K).re * (B.inner F F).re) := mul_le_mul_of_nonneg_left a hc.le
          _ = c * (B.inner K K).re * (B.inner F F).re := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right b (B.re_inner_nonneg F)
  have a := bound ψ
  rw [z,inner_zero_right,Complex.zero_re,zero_mul] at a
  have b : ‖⟪ψ,vec E⟫_ℂ‖^2 ≤ 0 := nonpos_of_mul_nonpos_right a hc
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm b (sq_nonneg _)))

end
end
end Theory.WilsonVacuum
