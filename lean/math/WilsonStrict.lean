import math.WilsonTwoColours

/-!
# One step in time does not kill a charged state

Every infinite-volume limit P of the Wilson theory gives positive probability to every nonempty
open condition on finitely many links (`Limit.mean_open`), by the conditional equations. For β > 0
the mean of ⟪F(fold z),F(z)⟫ in the axial gauge is strictly positive for every nonzero function F
of the slice 1 (`Limit.fold_strict`). So a nonzero local observable with one static charge has
a strictly positive correlation with itself one step later (`Limit.single_strict`). Such
observables are not gauge invariant, so this is not a statement about physical states.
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

theorem line_quiet (z : Cell → G) : line (quiet z) = fun _ => 1 := by
  refine (line_unique _ _ (fun _ _ => rfl) fun v => ?_).symm
  rw [quiet_time z (e := (v,0)) rfl,one_mul]

/-- Configurations with trivial time links are in the axial gauge. -/
theorem axial_of_quiet (z : Cell → G) : axial (quiet z) = quiet z := by
  funext e
  rw [axial,line_quiet,regauge_apply]
  group

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-! ## Full support -/

theorem heat_open (e : Cell) {f : C(Cell → G,ℝ)} (f0 : ∀ x, 0 ≤ f x) {y : Cell → G} {g : G}
    (p : 0 < f (Function.update y e g)) : 0 < heat R β ν e f y := by
  rw [heat_apply]
  refine div_pos ?_ (heat_mass R β ν e y)
  have cs := (set_cont (G := G) e).comp ((continuous_const (y := y)).prodMk continuous_id)
  have b (g : G) : 0 < bond R β e (Function.update y e g) := Real.exp_pos _
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := g)
    (((bond_cont R β e).comp cs).mul (f.continuous.comp cs)) (HasCompactSupport.of_compactSpace _)
    (fun g => mul_nonneg (b g).le (f0 _)) (mul_pos (b g) p).ne'

/-- **Every limit has full support.** -/
theorem _root_.Theory.WilsonVacuum.Limit.mean_open (h : Limit R ν β P) {s : Finset Cell}
    {f : C(Cell → G,ℝ)} (u : Uses s f) (f0 : ∀ x, 0 ≤ f x) {x₀ : Cell → G} (p : 0 < f x₀) :
    0 < ∫ x, f x ∂P := by
  classical
  have hp := h.prob
  suffices k : ∀ (B s : Finset Cell) (f : C(Cell → G,ℝ)), Uses s f → (∀ x, 0 ≤ f x) →
      (∀ x : Cell → G, ∃ x', (∀ e ∉ B, x' e = x e) ∧ 0 < f x') → 0 < ∫ x, f x ∂P by
    refine k s s f u f0 fun x => ⟨fun e => if e ∈ s then x₀ e else x e,fun e he => ite_eq_right he,?_⟩
    rwa [u _ x₀ fun e he => ite_eq_left he]
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro s f _ f0 a
    have p (x : Cell → G) : 0 < f x := by
      obtain ⟨x',e,q⟩ := a x
      rwa [show x' = x from funext fun i => e i (by simp)] at q
    refine (integral_pos_iff_support_of_nonneg f0 (obs_integrable P f)).mpr ?_
    rw [Set.eq_univ_of_forall (s := Function.support f) fun x => (p x).ne',measure_univ]
    exact one_pos
  | insert e B _ ih =>
    intro s f u f0 a
    rw [← h.heat_mean e u]
    refine ih _ (heat R β ν e f) (heat_uses u) (fun x => ?_) fun x => ?_
    · rw [heat_apply]
      exact div_nonneg (integral_nonneg fun g => mul_nonneg (Real.exp_pos _).le (f0 _))
        (heat_mass R β ν e x).le
    obtain ⟨x',k,q⟩ := a x
    refine ⟨Function.update x' e (x e),fun i hi => ?_,heat_open e f0 (g := x' e) ?_⟩
    · by_cases j : i = e
      · subst j; exact Function.update_self _ _ _
      rw [Function.update_of_ne j]
      exact k i (by simp [j,hi])
    rwa [Function.update_idem,Function.update_eq_self]

/-! ## Strict positivity -/

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Products of letters are dominated. -/
theorem word_dom {E : Finset Cell} {p : C(Cell → G,ℝ)}
    (hp : p ∈ Submonoid.closure (letters R E)) : ∃ k, Dom R E k p := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨e,he,k,rfl⟩ := hp
    exact ⟨1,Dom.tone he k⟩
  | one => exact ⟨0,Dom.one⟩
  | mul p q _ _ a b =>
    obtain ⟨k,d⟩ := a
    obtain ⟨l,c⟩ := b
    exact ⟨_,d.mul c⟩

variable [Nonempty N]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A continuous linear condition on products of letters holds for all functions of the links. -/
theorem word_all {E : Finset Cell} (φ : C(Cell → G,ℝ) →ₗ[ℝ] ℝ) (c : Continuous φ)
    (z : ∀ p ∈ Submonoid.closure (letters R E), φ p = 0) {f : C(Cell → G,ℝ)} (t : Thru R E f) :
    φ f = 0 := by
  have a : (Algebra.adjoin ℝ (letters R E) : Set C(Cell → G,ℝ)) ⊆ {f | φ f = 0} := fun p hp => by
    have hp : p ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (letters R E)) := hp
    rw [Algebra.adjoin_eq_span] at hp
    exact (Submodule.span_le (p := LinearMap.ker φ)).mpr (fun p hp => z p hp) hp
  exact closure_minimal a (isClosed_eq c continuous_const) t.mem

omit [Extra] in
theorem near_inner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b w : F} {ε : ℝ}
    (e : ‖w‖ = 4*ε) (ha : ‖a-w‖ ≤ ε) (hb : ‖b-w‖ ≤ ε) : 0 ≤ ⟪a,b⟫_ℝ := by
  have x : ⟪a,b⟫_ℝ = ‖w‖^2 + ⟪w,b-w⟫_ℝ + ⟪a-w,w⟫_ℝ + ⟪a-w,b-w⟫_ℝ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
    ring
  have e0 : 0 ≤ ε := (norm_nonneg _).trans ha
  have p1 := neg_le_of_abs_le ((abs_real_inner_le_norm w (b-w)).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg w)))
  have p2 := neg_le_of_abs_le ((abs_real_inner_le_norm (a-w) w).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg w)))
  have p3 := neg_le_of_abs_le ((abs_real_inner_le_norm (a-w) (b-w)).trans
    (mul_le_mul ha hb (norm_nonneg _) e0))
  rw [e] at p1 p2 x
  nlinarith only [x,p1,p2,p3,mul_nonneg e0 e0]

/-- **The fold is strictly positive on functions of the slice 1.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_strict (h : Limit R ν β P) (hb : 0 < β)
    {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 1 ∧ e.2 ≠ 0) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {t : C(Cell → G,F)} (tt : Thru R E t)
    {z₀ : Cell → G} (nz : t z₀ ≠ 0) : 0 < ∫ z, ⟪t (fold z),t z⟫_ℝ ∂P.map axial := by
  classical
  have hp := h.prob
  have cv := fold_cont (G := G)
  have ca := axial_cont (G := G)
  have lt : Late t := ⟨E,fun e he => ⟨(hE e he).2,(hE e he).1.ge⟩,tt.sees⟩
  refine (h.late_pos hb.le t.continuous lt).lt_of_ne' fun zero => ?_
  let κ : C(Cell → G,ℝ) := ⟨fun z => wall R β E z * ⟪t (fold z),t z⟫_ℝ,
    (wall R β E).continuous.mul ((t.continuous.comp cv).inner t.continuous)⟩
  let φ : C(Cell → G,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ z, κ z * f z ∂P.map axial
      map_add' := fun f g => by
        refine Eq.trans ?_ (integral_add (whole_int _ (κ.continuous.mul f.continuous))
          (whole_int _ (κ.continuous.mul g.continuous)))
        exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
      map_smul' := fun c f => by
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _) }
  have cφ : Continuous φ := (mean_cont (P.map axial)).comp
    ((continuous_const (y := κ)).mul continuous_id)
  let back : C(Cell → G,ℝ) →ₗ[ℝ] C(Cell → G,ℝ) :=
    (ContinuousMap.compRightAlgHom ℝ ℝ (foldMap (G := G))).toLinearMap
  have cback : Continuous back := ContinuousMap.continuous_precomp _
  -- the products of letters
  have words {v w : C(Cell → G,ℝ)} (hv : v ∈ Submonoid.closure (letters R E))
      (hw : w ∈ Submonoid.closure (letters R E)) : φ (back v * w) = 0 := by
    obtain ⟨k,dv⟩ := word_dom hv
    obtain ⟨l,dw⟩ := word_dom hw
    have a := h.clamp hb hE dv dw (s := t) (t := t) lt lt
    rw [zero,mul_zero,mul_zero,zero_mul] at a
    refine Eq.trans ?_ (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm a (sq_nonneg _)))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change Real.exp (-β * agree R E z (fold z)) * ⟪t (fold z),t z⟫_ℝ * (v (fold z) * w z) =
      Real.exp (-β * agree R E z (fold z)) * (v (fold z) * w z * ⟪t (fold z),t z⟫_ℝ)
    ring
  have half {v w : C(Cell → G,ℝ)} (hv : v ∈ Submonoid.closure (letters R E))
      (hw : Thru R E w) : φ (back v * w) = 0 :=
    word_all (φ ∘ₗ LinearMap.mulLeft ℝ (back v)) (cφ.comp (continuous_const.mul continuous_id))
      (fun w hw => words hv hw) hw
  have all {v w : C(Cell → G,ℝ)} (hv : Thru R E v) (hw : Thru R E w) : φ (back v * w) = 0 :=
    word_all (φ ∘ₗ LinearMap.mulRight ℝ w ∘ₗ back) (cφ.comp (cback.mul continuous_const))
      (fun v hv => half hv hw) hv
  -- a bump near a value of t
  let w₀ := t z₀
  let ε := ‖w₀‖/4
  have ε0 : 0 < ε := div_pos (norm_pos_iff.mpr nz) (by norm_num)
  have ew : ‖w₀‖ = 4*ε := by simp only [ε]; ring
  let b : C(Cell → G,ℝ) := ⟨fun z => max 0 (ε - ‖t z - w₀‖),by fun_prop⟩
  have tb : Thru R E b := tt.map (g := fun a : F => max 0 (ε - ‖a - w₀‖)) (by fun_prop)
  have b0 (z : Cell → G) : 0 ≤ b z := le_max_left _ _
  have bn {z : Cell → G} (k : b z ≠ 0) : ‖t z - w₀‖ ≤ ε := by
    by_contra! l
    exact k (max_eq_left (by linarith only [l]))
  have key := all tb tb
  let f : C(Cell → G,ℝ) := ⟨fun x => κ (axial x) * (b (fold (axial x)) * b (axial x)),by fun_prop⟩
  have e : φ (back b * b) = ∫ x, f x ∂P :=
    axial_mean (f := fun z => κ z * (b (fold z) * b z)) (by fun_prop)
  rw [e] at key
  have f0 (x : Cell → G) : 0 ≤ f x := by
    change 0 ≤ wall R β E (axial x) * ⟪t (fold (axial x)),t (axial x)⟫_ℝ *
      (b (fold (axial x)) * b (axial x))
    by_cases k : b (fold (axial x)) = 0 ∨ b (axial x) = 0
    · rw [mul_eq_zero.mpr k,mul_zero]
    push Not at k
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (near_inner ew (bn k.1) (bn k.2)))
      (mul_nonneg (b0 _) (b0 _))
  -- the configuration with this value in both slices
  let y := quiet (join z₀ z₀)
  have ay : axial y = y := axial_of_quiet _
  have y1 : t y = w₀ := tt.sees _ _ fun e he => by
    change quiet (join z₀ z₀) e = z₀ e
    rw [quiet_space _ (hE e he).2,join_up _ _ (hE e he).1.ge]
  have y0 : t (fold y) = w₀ := tt.sees _ _ fun e he => by
    change quiet (join z₀ z₀) (opp e) = z₀ e
    rw [quiet_space _ (e := opp e) (hE e he).2]
    change fold (join z₀ z₀) e = _
    rw [fold_join,join_up _ _ (hE e he).1.ge]
  have fy : 0 < f y := by
    change 0 < wall R β E (axial y) * ⟪t (fold (axial y)),t (axial y)⟫_ℝ *
      (max 0 (ε - ‖t (fold (axial y)) - w₀‖) * max 0 (ε - ‖t (axial y) - w₀‖))
    rw [ay,y0,y1,sub_self,norm_zero,sub_zero,max_eq_right ε0.le,real_inner_self_eq_norm_sq]
    exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.mpr nz) 2)) (mul_pos ε0 ε0)
  -- the function depends on finitely many links
  let g : (Cell → G) → ℝ := fun z => κ z * (b (fold z) * b z)
  have ug : ∀ x y, (∀ e ∈ E ∪ E.image opp, x e = y e) → g x = g y := fun x y k => by
    have x1 : ∀ e ∈ E, x e = y e := fun e he => k e (Finset.mem_union_left _ he)
    have x0 : ∀ e ∈ E, fold x e = fold y e := fun e he =>
      k _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    change Real.exp (-β * agree R E x (fold x)) * ⟪t (fold x),t x⟫_ℝ * (b (fold x) * b x) =
      Real.exp (-β * agree R E y (fold y)) * ⟪t (fold y),t y⟫_ℝ * (b (fold y) * b y)
    rw [agree_reads R E x y _ _ x1 x0,tt.sees x y x1,tt.sees _ _ x0,tb.sees x y x1,tb.sees _ _ x0]
  exact (h.mean_open (f := f) (axial_uses ug) f0 fy).ne' key

variable {I : Type} [Fintype I] [DecidableEq I] {S : Colour G I}

/-- **One step in time does not kill a state with one charge.** -/
theorem _root_.Theory.WilsonVacuum.Limit.single_strict (h : Limit R ν β P) (hb : 0 < β)
    {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) {B : (Cell → G) → Matrix I I ℂ}
    (tB : Thru R E B) {v : Axis → ℤ} (gB : ∀ g x, B (regauge g x) = S.ρ (g v) * B x)
    {x₀ : Cell → G} (nz : B x₀ ≠ 0) : 0 < corr P B 1 := by
  classical
  have cs := shift_cont (G := G) (1 • unit 0)
  have pair (g : (Axis → ℤ) → G) (x y : Cell → G) :
      ⟪B (regauge g x),B (regauge g y)⟫_ℝ = ⟪B x,B y⟫_ℝ := by
    rw [gB,gB,inner_mul_left,← Matrix.mul_assoc,← S.unitary,← map_mul,inv_mul_cancel,map_one,
      Matrix.one_mul]
  have k := h.fold_corr tB.cont (fun e he => (hE e he).1) tB.sees pair 0 0
  rw [show 0+0+1 = 1 by rfl] at k
  rw [← k]
  let t : C(Cell → G,Frob I) := ⟨fun z => ofMat (B (shift ((0+1) • unit 0) z)),
    ofMat_cont.comp (tB.cont.comp (shift_cont _))⟩
  refine h.fold_strict hb (E := E.image (moved ((0+1) • unit 0))) (fun e he => ?_) (t := t)
    ⟨t.continuous,fun x y l => ?_⟩ (z₀ := shift (-((0+1) • unit 0)) x₀) ?_
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_,(hE i hi).2⟩
    change (i.1 + (0+1) • unit 0) 0 = 1
    rw [Pi.add_apply,tick_self,(hE i hi).1]
    simp
  · exact congrArg ofMat (tB.fiber _ _ fun e he => l _ (Finset.mem_image_of_mem _ he))
  change B (shift _ (shift _ x₀)) ≠ 0
  rw [shift_shift,add_neg_cancel]
  convert nz using 2
  funext e
  simp [shift]

end

end
end Theory.WilsonScreening
