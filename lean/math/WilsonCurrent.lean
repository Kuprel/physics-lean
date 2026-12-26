import math.WilsonMoves
import math.WilsonMidplane
import math.WilsonGaussian

/-!
# Fluctuations of the plaquettes at large β

`far x` is the next time slice of a configuration, carried to time 0 along the time links. Up to
a change of gauge, the pair (x, far x) at time 0 consists of the two halves of a periodic
lattice which is cut in the middle of the time links. The weight of the cut plaquettes is
Gaussian in ρ(x) - ρ(far x), so `math.WilsonGaussian` applies. With b = β/N and d the real
dimension of the matrices this gives two bounds, in every infinite-volume limit and for every
β > 0:

* the fourth moment of ‖ρ(plaquette) - 1‖ is at most 48 d²/b² (`Limit.quartic_face`);
* b E⟪J,J'⟫ ≤ d ∑ φ(e)², where J is the sum of φ(e)(ρ(far x e) - ρ(x e)), read in a frame which
  is fixed by the links of one time slice, and J' is the same in the frame of the other slice
  (`Limit.current`).
-/

set_option autoImplicit false

namespace Theory.WilsonCurrent
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonGaussian
open Theory.WilsonPair (wrapFace)
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## The next time slice -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The next time slice, carried to the present one along the time links. -/
def far (x : Cell → G) : Cell → G := regauge (fun v => x (v,0)) (shift (unit 0) x)

theorem far_apply (x : Cell → G) (e : Cell) :
    far x e = x (e.1,0) * x (e.1 + unit 0,e.2) * (x (e.1 + unit e.2,0))⁻¹ := rfl

/-- The directions of the plaquette spanned by time and a spatial link. -/
def plaq (e : Cell) : Plane := ⟨(0,if e.2 = 0 then 1 else e.2),by
  by_cases h : e.2 = 0
  · simp [h]
  · simpa [h] using Fin.pos_of_ne_zero h⟩

theorem plaq_snd {e : Cell} (h : e.2 ≠ 0) : (plaq e).val.2 = e.2 := ite_eq_right h

theorem far_face {e : Cell} (h : e.2 ≠ 0) (x : Cell → G) :
    (grid unit).face (e.1,plaq e) x = far x e * (x e)⁻¹ := by
  simp only [Sides.face,grid,plaq,ite_eq_right h,far_apply,mul_assoc]

theorem far_cont [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (far : (Cell → G) → Cell → G) := by
  refine continuous_pi fun e => ?_
  simp only [far_apply]
  fun_prop

end

/-! ## Two halves of a periodic lattice -/

section
variable [Extra]
open Theory.WilsonMidplane Theory.WilsonMirror
variable {L : ℕ} [NeZero L] {H : ℕ} {G : Type} [Group G]

omit [NeZero L] in
theorem base_height {e : Cell} (h : e.1 0 = 0) : height (wrapSite L e.1) = 0 := by
  simp [height,wrapSite,h]

/-- The present slice of a glued configuration comes from the second half. -/
theorem near_glue (hL : L = 2*H) (x y : Link L → G) {e : Cell} (h0 : e.1 0 = 0)
    (h : e.2 ≠ 0) : unroll L (glue H x (midway y)) e =
      regauge (fun v => (unroll L y (v,0))⁻¹) (far (unroll L y)) e := by
  have s0 : height (wrapSite L e.1) = 0 := base_height h0
  have f : back (wrapSite L e.1) = wrapSite L e.1 := fixed_site hL _ (Or.inl s0) apart
  have a : wrapSite L (e.1 + unit 0) = wrapSite L e.1 + side L 0 := wrap_add L e.1 0
  change glue H x (midway y) (wrapSite L e.1,e.2) = (y (wrapSite L e.1,0))⁻¹ *
    (y (wrapSite L e.1,0) * y (wrapSite L (e.1 + unit 0),e.2) *
      (y (wrapSite L (e.1 + unit e.2),0))⁻¹) * ((y (wrapSite L (e.1 + unit e.2),0))⁻¹)⁻¹
  rw [glue_space _ _ _ _ h,ite_eq_right (by omega),midway_space _ _ h,f,a]
  group

/-- The next slice comes from the first half. -/
theorem far_glue (hL : L = 2*H) (hH : 1 ≤ H) (x y : Link L → G) {e : Cell} (h0 : e.1 0 = 0)
    (h : e.2 ≠ 0) : far (unroll L (glue H x (midway y))) e =
      regauge (fun v => (unroll L y (v,0))⁻¹) (far (unroll L x)) e := by
  have s0 : height (wrapSite L e.1) = 0 := base_height h0
  have s1 : height (wrapSite L e.1 + side L 0) = 1 := by
    have := height_step hL (wrapSite L e.1)
    omega
  have s2 : height (wrapSite L e.1 + side L e.2) = 0 := (height_side _ h).trans s0
  have f : back (wrapSite L e.1) = wrapSite L e.1 := fixed_site hL _ (Or.inl s0) apart
  have f' : back (wrapSite L e.1 + side L e.2) = wrapSite L e.1 + side L e.2 :=
    fixed_site hL _ (Or.inl s2) apart
  change glue H x (midway y) (wrapSite L e.1,0) *
      glue H x (midway y) (wrapSite L (e.1 + unit 0),e.2) *
        (glue H x (midway y) (wrapSite L (e.1 + unit e.2),0))⁻¹ = (y (wrapSite L e.1,0))⁻¹ *
    (x (wrapSite L e.1,0) * x (wrapSite L (e.1 + unit 0),e.2) *
      (x (wrapSite L (e.1 + unit e.2),0))⁻¹) * ((y (wrapSite L (e.1 + unit e.2),0))⁻¹)⁻¹
  rw [wrap_add,wrap_add,glue_time,ite_eq_left s0,glue_space _ _ _ _ h,ite_eq_left (by omega),glue_time,
    ite_eq_left s2,midway_time,midway_time,f,f']
  group

omit [NeZero L] in
theorem wing_far (x : Link L → G) {e : Cell} (h0 : e.1 0 = 0) (h : e.2 ≠ 0) :
    wing H x (wrapFace L (e.1,plaq e)) = far (unroll L x) e := by
  have s0 : height (wrapSite L e.1) = 0 := base_height h0
  unfold wing
  rw [ite_eq_left (show (wrapFace L (e.1,plaq e)).2.val.1 = 0 from rfl),
    ite_eq_left (show height (wrapFace L (e.1,plaq e)).1 = 0 from s0)]
  change x (wrapSite L e.1,0) * x (wrapSite L e.1 + side L 0,(plaq e).val.2) *
    (x (wrapSite L e.1 + side L (plaq e).val.2,0))⁻¹ = x (wrapSite L e.1,0) *
      x (wrapSite L (e.1 + unit 0),e.2) * (x (wrapSite L (e.1 + unit e.2),0))⁻¹
  rw [plaq_snd h,wrap_add,wrap_add]

end

section
variable [Extra]
open Theory.WilsonMidplane Theory.WilsonMirror WilsonResampling
variable {L : ℕ} [NeZero L] {H : ℕ} {G N : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- **The law of two neighbouring slices.** A gauge invariant function of the spatial links E at
time 0 and of the same links in the next slice is a mean over two independent halves. Its weight
is Gaussian in the links E, times a positive definite kernel. -/
theorem torus_pair (hL : L = 2*H) (hH : 1 ≤ H) {β : ℝ} (hb : 0 ≤ β) {E : Finset Cell}
    (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) (inj : Set.InjOn (wrap L) (E : Set Cell)) :
    ∃ (c : ℝ) (w : (Link L → G) → ℝ) (K : (Link L → G) → (Link L → G) → ℝ), 0 < c ∧
      Continuous w ∧ (∀ x, 0 ≤ w x) ∧ Squares K ∧
      ∀ Ψ : C((Cell → G) × (Cell → G),ℝ), (∀ h a b, Ψ (regauge h a,regauge h b) = Ψ (a,b)) →
        (∀ a a' b b' : Cell → G, (∀ e ∈ E, a e = a' e) → (∀ e ∈ E, b e = b' e) →
          Ψ (a,b) = Ψ (a',b')) →
        ∫ x, Ψ (unroll L x,far (unroll L x)) ∂law R ν L β =
          c * ∫ p : (Link L → G) × (Link L → G), w p.1 * w p.2 * Real.exp (K p.1 p.2) *
            Real.exp (-(β / Fintype.card N / 2) * ∑ e ∈ E,
              ‖R.ρ (far (unroll L p.1) e) - R.ρ (far (unroll L p.2) e)‖^2) *
            Ψ (far (unroll L p.2),far (unroll L p.1))
              ∂(Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν) := by
  classical
  let X := Link L → G
  let μ : Measure X := Measure.pi fun _ => ν
  let d := density (energy (L := L) R β)
  have hd : ∀ x, 0 < d x := density_pos _
  let q (e : Cell) : Site L × Plane := wrapFace L (e.1,plaq e)
  have qi : Set.InjOn q (E : Set Cell) := by
    intro e he i hi h
    refine inj he hi (Prod.ext (congrArg (fun p : Site L × Plane => p.1) h) ?_)
    have a := congrArg (fun p : Site L × Plane => p.2.val.2) h
    change (plaq e).val.2 = (plaq i).val.2 at a
    rwa [plaq_snd (hE e he).2,plaq_snd (hE i hi).2] at a
  let D := E.image q
  let r (x y : X) (p : Site L × Plane) : ℝ := R.trace (wing H x p * (wing H y p)⁻¹)
  let K (x y : X) : ℝ := β * ∑ p ∈ Dᶜ, r x y p
  have sK : Squares K := (Squares.sum Dᶜ (fun p x y => r x y p) fun p =>
    R.squares ((continuous_apply p).comp (wing_cont H))).scale hb
  let w (x : X) : ℝ := Real.exp (-cost R H β x)
  let U (x : X) : Cell → G := far (unroll L x)
  let Q (x y : X) : ℝ := ∑ e ∈ E, ‖R.ρ (U x e) - R.ρ (U y e)‖^2
  let c : ℝ := Real.exp (-β * (Fintype.card (Site L × Plane) - E.card))
  have n0 : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ker (x y : X) : R.kernel β (wing H x) (wing H y) =
      c * (Real.exp (K x y) * Real.exp (-(β / Fintype.card N / 2) * Q x y)) := by
    have s : R.interaction (wing H x) (wing H y) = ∑ p ∈ D, r x y p + ∑ p ∈ Dᶜ, r x y p :=
      (Finset.sum_add_sum_compl D _).symm
    have t : ∑ p ∈ D, r x y p = E.card - Q x y / (2 * Fintype.card N) := by
      rw [Finset.sum_image qi]
      have a : ∀ e ∈ E, r x y (q e) =
          1 - ‖R.ρ (U x e) - R.ρ (U y e)‖^2 / (2 * Fintype.card N) := by
        intro e he
        rw [← cost_norm R (U x e) (U y e)]
        simp only [r,q,wing_far _ (hE e he).1 (hE e he).2,U]
        ring
      rw [Finset.sum_congr rfl a,Finset.sum_sub_distrib,← Finset.sum_div]
      simp [Q]
    rw [Colour.kernel,← Real.exp_add,← Real.exp_add,s,t]
    congr 1
    simp only [K]
    field_simp
    ring
  have hZ := partition_pos μ d hd
  refine ⟨c / ∫ x, d x ∂μ,w,K,div_pos (Real.exp_pos _) hZ,(cost_cont R H β).neg.rexp,
    fun x => (Real.exp_pos _).le,sK,fun Ψ inv loc => ?_⟩
  have cu := unroll_cont (G := G) L
  have cf := far_cont (G := G)
  let F : C(X,ℝ) := ⟨fun x => Ψ (unroll L x,far (unroll L x)),by fun_prop⟩
  have a : ∫ x, F x ∂tilt μ d = mean μ d F := integral_tilt μ d hd F
  have g : MeasurePreserving (fun p : X × X => glue H p.1 (midway p.2)) (μ.prod μ) μ :=
    (glue_prior ν H).comp ((MeasurePreserving.id μ).prod (midway_prior ν))
  have i := integral_map (μ := μ.prod μ) g.measurable.aemeasurable
    (f := fun x => (d*F) x) (d*F).continuous.aestronglyMeasurable
  rw [g.map_eq] at i
  rw [law_eq]
  refine a.trans ?_
  change (∫ x, (d*F) x ∂μ) / (∫ x, d x ∂μ) = _
  rw [i,div_mul_eq_mul_div,← integral_const_mul]
  refine congrArg (· / ∫ x, d x ∂μ) (integral_congr_ae (Eventually.of_forall fun p => ?_))
  have k : Ψ (unroll L (glue H p.1 (midway p.2)),far (unroll L (glue H p.1 (midway p.2)))) =
      Ψ (U p.2,U p.1) :=
    (loc _ _ _ _ (fun e he => near_glue hL p.1 p.2 (hE e he).1 (hE e he).2)
      fun e he => far_glue hL hH p.1 p.2 (hE e he).1 (hE e he).2).trans (inv _ _ _)
  change density (energy R β) (glue H p.1 (midway p.2)) *
    Ψ (unroll L (glue H p.1 (midway p.2)),far (unroll L (glue H p.1 (midway p.2)))) = _
  rw [k,glue_weight R hL,ker]
  simp only [w,Q,U]
  ring

/-! ## The two bounds on a torus -/

/-- The fourth moment of a plaquette through time. -/
theorem torus_quartic (hL : L = 2*H) (hH : 1 ≤ H) {β : ℝ} (hb : 0 < β) {e : Cell}
    (h0 : e.1 0 = 0) (h : e.2 ≠ 0) : (β / Fintype.card N)^2 *
      ∫ x, ‖R.ρ (far (unroll L x) e) - R.ρ (unroll L x e)‖^4 ∂law R ν L β ≤
        48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2 := by
  classical
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b := β / Fintype.card N with hbd
  have b0 : 0 < b := div_pos hb n0
  obtain ⟨c,w,K,hc,cw,pw,hK,f⟩ := torus_pair R ν hL hH hb.le (E := {e})
    (by simpa using ⟨h0,h⟩) (by simp)
  let X := Link L → G
  let μ : Measure X := Measure.pi fun _ => ν
  have cρ := R.cont
  have cu := unroll_cont (G := G) L
  have cf := far_cont (G := G)
  let Φ (x : X) : Matrix N N ℂ := R.ρ (far (unroll L x) e)
  have cΦ : Continuous Φ := by fun_prop
  have cW := weight_cont (V := Matrix N N ℂ) b cw hK cΦ
  let B := stdOrthonormalBasis ℝ (Matrix N N ℂ)
  have one := f 1 (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have four := f ⟨fun p => ‖R.ρ (p.2 e) - R.ρ (p.1 e)‖^4,by fun_prop⟩ (fun g a a' => by
      change ‖R.ρ (g e.1 * a' e * (g (e.1 + unit e.2))⁻¹) -
        R.ρ (g e.1 * a e * (g (e.1 + unit e.2))⁻¹)‖^4 = ‖R.ρ (a' e) - R.ρ (a e)‖^4
      rw [map_mul,map_mul,map_mul,map_mul,← sub_mul,← mul_sub,norm_right,norm_left])
    (fun a a' b b' p q => by
      change ‖R.ρ (b e) - R.ρ (a e)‖^4 = ‖R.ρ (b' e) - R.ρ (a' e)‖^4
      rw [p e (by simp),q e (by simp)])
  simp only [Finset.sum_singleton,one_apply,mul_one,integral_const,
    smul_eq_mul,ContinuousMap.coe_mk] at one four
  have pl := probability R ν L β
  rw [probReal_univ] at one
  have W1 : c * ∫ p, weight b w K Φ p ∂μ.prod μ = 1 := one.symm
  have W4 : ∫ x, ‖R.ρ (far (unroll L x) e) - R.ρ (unroll L x e)‖^4 ∂law R ν L β =
      c * ∫ p, weight b w K Φ p * ‖Φ p.1 - Φ p.2‖^4 ∂μ.prod μ := four
  have low (D : Matrix N N ℂ) : ‖D‖^4 ≤
      (Module.finrank ℝ (Matrix N N ℂ) : ℝ) * ∑ i, ⟪D,B i⟫_ℝ^4 := by
    have s : ‖D‖^2 = ∑ i, ⟪D,B i⟫_ℝ^2 := by
      rw [← real_inner_self_eq_norm_sq,← B.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm D (B i),sq]
    have t := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ⟪D,B i⟫_ℝ^2)
    rw [← s,Finset.card_univ,Fintype.card_fin] at t
    calc ‖D‖^4 = (‖D‖^2)^2 := by ring
      _ ≤ _ := t
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
  have int {g : X × X → ℝ} (hg : Continuous g) : Integrable g (μ.prod μ) := compact_int μ hg
  have pW := weight_nonneg (V := Matrix N N ℂ) b pw K Φ
  have up : ∫ p, weight b w K Φ p * ‖Φ p.1 - Φ p.2‖^4 ∂μ.prod μ ≤
      (Module.finrank ℝ (Matrix N N ℂ) : ℝ) *
        ∑ i, ∫ p, weight b w K Φ p * ⟪Φ p.1 - Φ p.2,B i⟫_ℝ^4 ∂μ.prod μ := by
    rw [← integral_finsetSum _ (fun i _ => int (by fun_prop)),← integral_const_mul]
    refine integral_mono (int (by fun_prop)) (int (by fun_prop)) fun p => ?_
    dsimp only
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low _) (pW p)
  have each (i) := quartic μ b0 cw pw hK cΦ (B.orthonormal.1 i)
  have all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  rw [W4]
  set I4 := ∫ p, weight b w K Φ p * ‖Φ p.1 - Φ p.2‖^4 ∂μ.prod μ
  set S4 := ∑ i, ∫ p, weight b w K Φ p * ⟪Φ p.1 - Φ p.2,B i⟫_ℝ^4 ∂μ.prod μ
  set I0 := ∫ p, weight b w K Φ p ∂μ.prod μ
  set m := (Module.finrank ℝ (Matrix N N ℂ) : ℝ)
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  calc b^2 * (c * I4) = c * (b^2 * I4) := by ring
    _ ≤ c * (b^2 * (m * S4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up (sq_nonneg b)) hc.le
    _ = c * m * (b^2 * S4) := by ring
    _ ≤ c * m * (m * (48 * I0)) := mul_le_mul_of_nonneg_left all (mul_nonneg hc.le m0)
    _ = 48 * m^2 * (c * I0) := by ring
    _ = 48 * m^2 := by rw [W1,mul_one]

end

/-! ## Currents in a frame -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- A frame at every site. A change of gauge acts on it at that site and at the origin. At the
ends of the links with φ ≠ 0 it is read from the links of E. -/
structure Frame (φ : Cell → ℝ) (E : Finset Cell) (V : (Cell → G) → (Axis → ℤ) → G) : Prop where
  cont : ∀ v, Continuous fun x => V x v
  turn : ∀ h x v, V (regauge h x) v = h 0 * V x v * (h v)⁻¹
  here : ∀ x y, (∀ e ∈ E, x e = y e) → ∀ e ∈ E, φ e ≠ 0 →
    V x e.1 = V y e.1 ∧ V x (e.1 + unit e.2) = V y (e.1 + unit e.2)

/-- The sum of φ(e)(ρ(a e) - ρ(c e)) over the links of E, carried to the origin in the frame of
the configuration u. -/
def drift (V : (Cell → G) → (Axis → ℤ) → G) (φ : Cell → ℝ) (E : Finset Cell)
    (u a c : Cell → G) : Matrix N N ℂ :=
  ∑ e ∈ E, φ e • (R.ρ (V u e.1) * (R.ρ (a e) - R.ρ (c e)) * (R.ρ (V u (e.1 + unit e.2)))ᴴ)

variable {R} {V : (Cell → G) → (Axis → ℤ) → G} {φ : Cell → ℝ} {E : Finset Cell}

theorem drift_regauge (F : Frame φ E V) (h : (Axis → ℤ) → G) (u a c : Cell → G) :
    drift R V φ E (regauge h u) (regauge h a) (regauge h c) =
      R.ρ (h 0) * drift R V φ E u a c * (R.ρ (h 0))ᴴ := by
  unfold drift
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,F.turn,F.turn,regauge_apply,regauge_apply,← R.unitary,
    ← R.unitary,← R.unitary]
  congr 1
  simp only [mul_sub,sub_mul,← map_mul]
  congr 2 <;> group

theorem drift_local (F : Frame φ E V) {u u' a a' c c' : Cell → G} (hu : ∀ e ∈ E, u e = u' e)
    (ha : ∀ e ∈ E, a e = a' e) (hc : ∀ e ∈ E, c e = c' e) :
    drift R V φ E u a c = drift R V φ E u' a' c' :=
  Finset.sum_congr rfl fun e he => by
    by_cases h : φ e = 0
    · rw [h,zero_smul,zero_smul]
    rw [(F.here u u' hu e he h).1,(F.here u u' hu e he h).2,ha e he,hc e he]

theorem drift_cont (F : Frame φ E V) {X : Type} [TopologicalSpace X] {u a c : X → Cell → G}
    (hu : Continuous u) (ha : Continuous a) (hc : Continuous c) :
    Continuous fun x => drift R V φ E (u x) (a x) (c x) := by
  have := R.cont
  refine continuous_finsetSum _ fun e _ => ?_
  have p := (F.cont e.1).comp hu
  have q := (F.cont (e.1 + unit e.2)).comp hu
  have p' : Continuous fun x => R.ρ (V (u x) e.1) := this.comp p
  have q' : Continuous fun x => R.ρ (V (u x) (e.1 + unit e.2)) := this.comp q
  have a' : Continuous fun x => R.ρ (a x e) := by fun_prop
  have c' : Continuous fun x => R.ρ (c x e) := by fun_prop
  exact ((p'.mul (a'.sub c')).mul q'.star).const_smul (φ e)

end

section
variable [Extra]
open Theory.WilsonMidplane Theory.WilsonMirror
variable {L : ℕ} [NeZero L] {H : ℕ} {G N : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {V : (Cell → G) → (Axis → ℤ) → G} {E : Finset Cell}

/-- Domination for a current which is read in the frames of both slices. -/
theorem torus_current (hL : L = 2*H) (hH : 1 ≤ H) {β : ℝ} (hb : 0 < β)
    (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) (inj : Set.InjOn (wrap L) (E : Set Cell))
    {φ : Cell → ℝ} (F : Frame φ E V) : β / Fintype.card N *
      ∫ x, ⟪drift R V φ E (far (unroll L x)) (far (unroll L x)) (unroll L x),
        drift R V φ E (unroll L x) (far (unroll L x)) (unroll L x)⟫_ℝ ∂law R ν L β ≤
      Module.finrank ℝ (Matrix N N ℂ) * ∑ e ∈ E, φ e^2 := by
  classical
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b := β / Fintype.card N with hbd
  have b0 : 0 < b := div_pos hb n0
  obtain ⟨c,w,K,hc,cw,pw,hK,f⟩ := torus_pair R ν hL hH hb.le hE inj
  let X := Link L → G
  let μ : Measure X := Measure.pi fun _ => ν
  have cρ := R.cont
  have cu := unroll_cont (G := G) L
  have cf := far_cont (G := G)
  let U (x : X) : Cell → G := far (unroll L x)
  have cU : Continuous U := by fun_prop
  let W := PiLp 2 fun _ : E => Matrix N N ℂ
  let Φ (x : X) : W := WithLp.toLp 2 fun e => R.ρ (U x e)
  let B := stdOrthonormalBasis ℝ (Matrix N N ℂ)
  let g (i) (x : X) : W := WithLp.toLp 2 fun e =>
    φ e • ((R.ρ (V (U x) e.1.1))ᴴ * B i * R.ρ (V (U x) (e.1.1 + unit e.1.2)))
  have cΦ : Continuous Φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e => by fun_prop)
  have cg (i) : Continuous (g i) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e => ?_)
    have p : Continuous fun x => R.ρ (V (U x) e.1.1) := cρ.comp ((F.cont _).comp cU)
    have q : Continuous fun x => R.ρ (V (U x) (e.1.1 + unit e.1.2)) :=
      cρ.comp ((F.cont _).comp cU)
    exact ((p.star.mul continuous_const).mul q).const_smul (φ e)
  have pair (i) (x y z : X) : ⟪Φ x - Φ y,g i z⟫_ℝ =
      ⟪drift R V φ E (U z) (U x) (U y),B i⟫_ℝ := by
    rw [PiLp.inner_apply,drift,sum_inner,← Finset.sum_coe_sort E]
    refine Finset.sum_congr rfl fun e _ => ?_
    change ⟪R.ρ (U x e) - R.ρ (U y e),φ e • ((R.ρ (V (U z) e.1.1))ᴴ * B i *
      R.ρ (V (U z) (e.1.1 + unit e.1.2)))⟫_ℝ = _
    rw [inner_smul_right,inner_smul_left,WilsonFrobenius.inner_mul_right,
      Matrix.conjTranspose_conjTranspose,WilsonFrobenius.inner_mul_left,conj_trivial,mul_assoc]
  have size (i) (x : X) : ‖g i x‖^2 = ∑ e ∈ E, φ e^2 := by
    rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_coe_sort E]
    refine Finset.sum_congr rfl fun e _ => ?_
    change ‖φ e • ((R.ρ (V (U x) e.1.1))ᴴ * B i * R.ρ (V (U x) (e.1.1 + unit e.1.2)))‖^2 = _
    rw [norm_smul,norm_right,← R.unitary,norm_left,B.orthonormal.1 i,mul_one,Real.norm_eq_abs,
      sq_abs]
  let J (p : X × X) : ℝ := ⟪drift R V φ E (U p.1) (U p.1) (U p.2),
    drift R V φ E (U p.2) (U p.1) (U p.2)⟫_ℝ
  have cJ : Continuous J := (drift_cont F (cU.comp continuous_fst) (cU.comp continuous_fst)
    (cU.comp continuous_snd)).inner (drift_cont F (cU.comp continuous_snd)
      (cU.comp continuous_fst) (cU.comp continuous_snd))
  have sumJ (p : X × X) : ∑ i, ⟪Φ p.1 - Φ p.2,g i p.1⟫_ℝ * ⟪Φ p.1 - Φ p.2,g i p.2⟫_ℝ = J p := by
    simp only [pair,J]
    rw [← B.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (drift R V φ E (U p.2) (U p.1) (U p.2))]
  have sumg (p : X × X) : ∑ i, ⟪g i p.1,g i p.2⟫_ℝ ≤
      Module.finrank ℝ (Matrix N N ℂ) * ∑ e ∈ E, φ e^2 := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ (∑ e ∈ E, φ e^2) fun i _ => ?_).trans_eq
      (by rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
    have a := real_inner_le_norm (g i p.1) (g i p.2)
    have b1 := size i p.1
    have b2 := size i p.2
    nlinarith only [a,b1,b2,sq_nonneg (‖g i p.1‖ - ‖g i p.2‖)]
  have int {k : X × X → ℝ} (hk : Continuous k) : Integrable k (μ.prod μ) := compact_int μ hk
  have cW := weight_cont (V := W) b cw hK cΦ
  have pW := weight_nonneg (V := W) b pw K Φ
  have each (i) := quadratic μ b0 cw pw hK cΦ (cg i)
  have all := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => each i
  rw [← integral_finsetSum _ (fun i _ => int (by
    have := cg i
    fun_prop))] at all
  set M : ℝ := Module.finrank ℝ (Matrix N N ℂ) * ∑ e ∈ E, φ e^2 with hM
  have main : b * ∫ p, weight b w K Φ p * J p ∂μ.prod μ ≤
      M * ∫ p, weight b w K Φ p ∂μ.prod μ := by
    rw [← integral_const_mul,← integral_const_mul,← sub_nonpos,
      ← integral_sub (int (by fun_prop)) (int (by fun_prop))]
    refine le_trans (integral_mono (int (by fun_prop)) (int (by
      have := cg
      fun_prop)) fun p => ?_) all
    dsimp only
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,sumJ]
    have a := mul_le_mul_of_nonneg_left (sumg p) (pW p)
    linarith only [a]
  have Q (p : X × X) : ∑ e ∈ E, ‖R.ρ (far (unroll L p.1) e) - R.ρ (far (unroll L p.2) e)‖^2 =
      ‖Φ p.1 - Φ p.2‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_coe_sort E]
    rfl
  have one := f 1 (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have two := f ⟨fun p => ⟪drift R V φ E p.2 p.2 p.1,drift R V φ E p.1 p.2 p.1⟫_ℝ,
      (drift_cont F continuous_snd continuous_snd continuous_fst).inner
        (drift_cont F continuous_fst continuous_snd continuous_fst)⟩ (fun h a a' => by
      change ⟪drift R V φ E (regauge h a') (regauge h a') (regauge h a),
        drift R V φ E (regauge h a) (regauge h a') (regauge h a)⟫_ℝ =
          ⟪drift R V φ E a' a' a,drift R V φ E a a' a⟫_ℝ
      rw [drift_regauge F,drift_regauge F,WilsonFrobenius.inner_mul_right,
        Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc (R.ρ (h 0) * _),star_mul_self,
        Matrix.mul_one,WilsonFrobenius.inner_mul_left,← Matrix.mul_assoc,star_mul_self,
        Matrix.one_mul]) (fun a a' c c' p q => by
      change ⟪drift R V φ E c c a,drift R V φ E a c a⟫_ℝ =
        ⟪drift R V φ E c' c' a',drift R V φ E a' c' a'⟫_ℝ
      rw [drift_local F q q p,drift_local F p q p])
  simp only [Q,one_apply,mul_one,integral_const,smul_eq_mul,
    ContinuousMap.coe_mk] at one two
  have pl := probability R ν L β
  rw [probReal_univ] at one
  have W1 : c * ∫ p, weight b w K Φ p ∂μ.prod μ = 1 := one.symm
  have W2 : ∫ x, ⟪drift R V φ E (far (unroll L x)) (far (unroll L x)) (unroll L x),
      drift R V φ E (unroll L x) (far (unroll L x)) (unroll L x)⟫_ℝ ∂law R ν L β =
        c * ∫ p, weight b w K Φ p * J p ∂μ.prod μ := two
  rw [W2]
  calc b * (c * ∫ p, weight b w K Φ p * J p ∂μ.prod μ) =
        c * (b * ∫ p, weight b w K Φ p * J p ∂μ.prod μ) := by ring
    _ ≤ c * (M * ∫ p, weight b w K Φ p ∂μ.prod μ) := mul_le_mul_of_nonneg_left main hc.le
    _ = M * (c * ∫ p, weight b w K Φ p ∂μ.prod μ) := by ring
    _ = M := by rw [W1,mul_one]

end

/-! ## Infinite volume -/

section
variable [Extra]
variable {G : Type} [Group G]

theorem face_shift (v w : Axis → ℤ) (q : Plane) (x : Cell → G) :
    (grid unit).face (w,q) (shift v x) = (grid unit).face (w + v,q) x := by
  simp only [Sides.face,grid,shift,add_right_comm]

/-- A relabeling of the axes makes the first direction of a plaquette the time. -/
theorem face_turn (q : Plane) (x : Cell → G) :
    (grid unit).face (0,plaq (0,q.val.2)) (turn (swap q.val.1) x) = (grid unit).face (0,q) x := by
  have j0 : q.val.2 ≠ 0 := fun k => by
    have := q.2
    rw [k] at this
    exact absurd this (by simp)
  have ji : q.val.2 ≠ q.val.1 := q.2.ne'
  have a : (swap q.val.1).symm q.val.2 = q.val.2 := by
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne j0 ji]
  have b : (swap q.val.1).symm 0 = q.val.1 := by rw [Equiv.symm_swap,Equiv.swap_apply_left]
  have u (k : Axis) : unit k ∘ (swap q.val.1) = unit ((swap q.val.1).symm k) := by
    funext l
    simp only [Function.comp_apply,unit,Pi.single_apply]
    exact if_congr (by rw [Equiv.eq_symm_apply]) rfl rfl
  have z : (0 : Axis → ℤ) ∘ (swap q.val.1) = 0 := rfl
  have p : (plaq ((0 : Axis → ℤ),q.val.2)).val.2 = q.val.2 := ite_eq_right j0
  have p' : (plaq ((0 : Axis → ℤ),q.val.2)).val.1 = 0 := rfl
  simp only [Sides.face,grid,turn,zero_add,p,p',a,b,u,z]

variable {N : Type} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem face_cont (p : (Axis → ℤ) × Plane) : Continuous ((grid unit).face (G := G) p) := by
  unfold Sides.face
  fun_prop

theorem wrap_injOn {E : Finset Cell} {n : ℕ} (h : E.sup size ≤ n) :
    Set.InjOn (wrap (2*n+1+1)) (E : Set Cell) :=
  (wrap_inj (2*n+1+1) (m := n) (by omega)).mono fun e he =>
    Finset.mem_coe.mpr (mem_box.mpr ((Finset.le_sup (f := size) (Finset.mem_coe.mp he)).trans h))

theorem _root_.Theory.WilsonVacuum.Limit.quartic_time (h : Limit R ν β P) (hb : 0 < β) {e : Cell}
    (h0 : e.1 0 = 0) (he : e.2 ≠ 0) : (β / Fintype.card N)^2 *
      ∫ x, ‖R.ρ (far x e) - R.ρ (x e)‖^4 ∂P ≤ 48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2 := by
  obtain ⟨l,nb,hl,t⟩ := h.tends
  have cρ := R.cont
  have cf := far_cont (G := G)
  let f : C(Cell → G,ℝ) := ⟨fun x => ‖R.ρ (far x e) - R.ρ (x e)‖^4,by fun_prop⟩
  refine le_of_tendsto ((t f).const_mul _) (Eventually.of_forall fun n => ?_)
  rw [torus_integral]
  exact torus_quartic R ν (L := 2*n+1+1) (H := n+1) (by ring) (by omega) hb h0 he

/-- **The plaquettes are close to the identity at large β.** This is a bound for the fourth
moment, uniform in the plaquette, for every infinite-volume limit and every β > 0. -/
theorem _root_.Theory.WilsonVacuum.Limit.quartic_face (h : Limit R ν β P) (hb : 0 < β)
    (p : (Axis → ℤ) × Plane) : (β / Fintype.card N)^2 *
      ∫ x, ‖R.ρ ((grid unit).face p x) - 1‖^4 ∂P ≤
        48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2 := by
  have cρ := R.cont
  -- plaquettes through time at the origin
  have time (j : Axis) (hj : j ≠ 0) : (β / Fintype.card N)^2 *
      ∫ x, ‖R.ρ ((grid unit).face (0,plaq (0,j)) x) - 1‖^4 ∂P ≤
        48 * (Module.finrank ℝ (Matrix N N ℂ) : ℝ)^2 := by
    refine (le_of_eq ?_).trans (h.quartic_time hb (e := (0,j)) rfl hj)
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
    have a := far_face (e := (0,j)) hj x
    dsimp only at a ⊢
    rw [a,norm_ratio]
  obtain ⟨v,q⟩ := p
  -- move the plaquette to the origin
  have c (q : Plane) : Continuous fun x : Cell → G => ‖R.ρ ((grid unit).face (0,q) x) - 1‖^4 := by
    have := face_cont (G := G) (0,q)
    fun_prop
  have m : ∫ x, ‖R.ρ ((grid unit).face (v,q) x) - 1‖^4 ∂P =
      ∫ x, ‖R.ρ ((grid unit).face (0,q) x) - 1‖^4 ∂P := by
    have k := h.translate v
    have i := integral_map (μ := P) k.measurable.aemeasurable (c q).aestronglyMeasurable
    rw [k.map_eq] at i
    rw [i]
    simp only [face_shift,zero_add]
  rw [m]
  by_cases h0 : q.val.1 = 0
  · have j0 : q.val.2 ≠ 0 := fun k => by
      have := q.2
      rw [h0,k] at this
      exact absurd this (by simp)
    have e : plaq ((0 : Axis → ℤ),q.val.2) = q :=
      Subtype.ext (Prod.ext h0.symm (ite_eq_right j0))
    rw [← e]
    exact time _ j0
  have j0 : q.val.2 ≠ 0 := fun k => by
    have := q.2
    rw [k] at this
    exact absurd this (by simp)
  have k := h.turn (swap q.val.1)
  have i := integral_map (μ := P) k.measurable.aemeasurable
    (c (plaq (0,q.val.2))).aestronglyMeasurable
  rw [k.map_eq] at i
  have w := time _ j0
  rw [i] at w
  simpa only [face_turn q] using w

/-- **Domination for a current between two time slices.** -/
theorem _root_.Theory.WilsonVacuum.Limit.current (h : Limit R ν β P) (hb : 0 < β)
    {V : (Cell → G) → (Axis → ℤ) → G} {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0)
    {φ : Cell → ℝ} (F : Frame φ E V) : β / Fintype.card N *
      ∫ x, ⟪drift R V φ E (far x) (far x) x,drift R V φ E x (far x) x⟫_ℝ ∂P ≤
        Module.finrank ℝ (Matrix N N ℂ) * ∑ e ∈ E, φ e^2 := by
  obtain ⟨l,nb,hl,t⟩ := h.tends
  have cf := far_cont (G := G)
  let f : C(Cell → G,ℝ) :=
    ⟨fun x => ⟪drift R V φ E (far x) (far x) x,drift R V φ E x (far x) x⟫_ℝ,
      (drift_cont F cf cf continuous_id).inner (drift_cont F continuous_id cf continuous_id)⟩
  refine le_of_tendsto ((t f).const_mul _) ?_
  filter_upwards [(eventually_ge_atTop (E.sup size)).filter_mono hl] with n hn
  rw [torus_integral]
  exact torus_current R ν (L := 2*n+1+1) (H := n+1) (by ring) (by omega) hb hE (wrap_injOn hn) F

end

end
end Theory.WilsonCurrent
