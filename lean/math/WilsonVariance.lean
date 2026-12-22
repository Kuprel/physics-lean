import math.WilsonProbe
import math.WilsonFlow
import math.WilsonSkew

/-!
# The observable keeps a fixed variance at large β

Move finitely many links along a one-parameter subgroup by angles r a(e) with r = 1/√b. In the
gauge of the comb the move does not depend on the links which are moved, so `Limit.skew` applies.
Two facts follow for large β.

* The mean square of the density of the move is at most 2 exp(L² ∑ (curl a)²), with L the speed
  of the subgroup (`density_square`). The first order in the angles drops out, because the density
  is compared with the one for the opposite move.
* The move changes the multiple 1/(r ∑ ψ curl a) of the weighted sum of plaquettes by a conjugate
  of the velocity X, up to an error which is small in the mean (`shifted`).

For every configuration one of finitely many conjugates raises `probe` by at least L²/2. So the
variance of `probe` has a lower bound which depends on a only through ∑ (curl a)² (`variance`).
-/

set_option autoImplicit false

namespace Theory.WilsonVariance
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCurrent Theory.WilsonComb
open Theory.WilsonRough Theory.WilsonProbe Theory.WilsonFlow
open Theory.WilsonPair (cost)
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Moves along the flow -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N} (Γ : Flow R) (a : Cell → ℝ) (S : Finset Cell)

/-- The factors on the links of S for the direction g and the flow time s. -/
def push (g : G) (s : ℝ) (x : Cell → G) : S → G := fun e =>
  (comb x (e.1.1 + unit e.1.2))⁻¹ * (g * Γ.path (s * a e.1) * g⁻¹) * comb x (e.1.1 + unit e.1.2)

/-- The configuration after the move. -/
def slip (g : G) (s : ℝ) (x : Cell → G) : Cell → G := x * fill S (push Γ a S g s x)

variable {Γ a S} (hS : ∀ e ∈ S, ¬Tree e) (ha : ∀ e ∉ S, a e = 0)

include hS in
omit [TopologicalSpace G] in
/-- The comb does not see the links of S. -/
theorem comb_fill (u : S → G) (x : Cell → G) : comb (x * fill S u) = comb x :=
  comb_tree fun e he => by
    rw [Pi.mul_apply,fill_away S u fun h => hS e h he,mul_one]

include hS in
theorem push_fill (g : G) (s : ℝ) (x : Cell → G) (u : S → G) :
    push Γ a S g s (x * fill S u) = push Γ a S g s x := by
  funext e
  simp only [push,comb_fill hS]

include hS in
theorem comb_slip (g : G) (s : ℝ) (x : Cell → G) : comb (slip Γ a S g s x) = comb x :=
  comb_fill hS _ x

include hS ha in
/-- In the gauge of the comb each link is multiplied by a conjugate of the flow. -/
theorem fix_slip (g : G) (s : ℝ) (x : Cell → G) (e : Cell) :
    fix (slip Γ a S g s x) e = fix x e * (g * Γ.path (s * a e) * g⁻¹) := by
  rw [fix_apply,fix_apply,comb_slip hS,slip,Pi.mul_apply]
  by_cases h : e ∈ S
  · rw [fill_here S _ ⟨e,h⟩]
    simp only [push]
    group
  rw [fill_away S _ h,ha e h,mul_zero,Γ.zero]
  group

include hS in
theorem slip_slip (g : G) (s : ℝ) (x : Cell → G) :
    slip Γ a S g (-s) (slip Γ a S g s x) = x := by
  have e : push Γ a S g (-s) (slip Γ a S g s x) = push Γ a S g (-s) x := push_fill hS _ _ _ _
  rw [slip,e,slip,mul_assoc,← fill_mul]
  have z : push Γ a S g s x * push Γ a S g (-s) x = 1 := by
    funext i
    simp only [Pi.mul_apply,Pi.one_apply,push,neg_mul,Γ.neg]
    group
  have o : fill S (1 : S → G) = 1 := by
    funext i
    by_cases h : i ∈ S <;> simp [fill,h]
  rw [z,o,mul_one]

theorem push_cont [IsTopologicalGroup G] (g : G) (s : ℝ) : Continuous (push Γ a S g s) := by
  refine continuous_pi fun e => ?_
  have c := (comb_word (R := R) (e.1.1 + unit e.1.2)).cont
  unfold push
  fun_prop

theorem slip_cont [IsTopologicalGroup G] (g : G) (s : ℝ) : Continuous (slip Γ a S g s) :=
  continuous_id.mul ((fill_cont S).comp (push_cont g s))

/-! ## Plaquettes after the move -/

variable (a) in
/-- The four angles around a plaquette. -/
def angles (p : (Axis → ℤ) × Plane) (j : Fin 4) : ℝ := a (edge p j)

/-- The four links of a plaquette in the gauge of the comb, read in the direction g. -/
def links (g : G) (p : (Axis → ℤ) × Plane) (x : Cell → G) (j : Fin 4) : G :=
  g⁻¹ * fix x (edge p j) * g

theorem links_strain (g : G) (p : (Axis → ℤ) × Plane) (x : Cell → G) :
    strain R (links g p x) = around4 R p (fix x) := by
  have e (y : G) : ‖R.ρ (g⁻¹ * y * g) - 1‖ = ‖R.ρ y - 1‖ := by
    simpa only [inv_inv] using norm_conj_one R g⁻¹ y
  simp only [strain,links,e,around4]

include hS ha in
theorem face_slip (g : G) (s : ℝ) (p : (Axis → ℤ) × Plane) (x : Cell → G) :
    (grid unit).face p (fix (slip Γ a S g s x)) =
      g * bent Γ (angles a p) (links g p x) s * g⁻¹ := by
  rw [face_edge]
  simp only [fix_slip hS ha,bent,links,angles]
  group

theorem face_still (g : G) (p : (Axis → ℤ) × Plane) (x : Cell → G) :
    (grid unit).face p (fix x) = g * bent Γ (angles a p) (links g p x) 0 * g⁻¹ := by
  rw [face_edge,bent_zero]
  simp only [links]
  group

theorem curl_angles (p : (Axis → ℤ) × Plane) :
    angles a p 0 + angles a p 1 - angles a p 2 - angles a p 3 = curl a p := rfl

/-- The constant of `plaquette_flow` for the angles around p. -/
def factor (Γ : Flow R) (a : Cell → ℝ) (p : (Axis → ℤ) × Plane) : ℝ :=
  (plaquette_flow Γ (angles a p)).choose

theorem factor_nonneg (p : (Axis → ℤ) × Plane) : 0 ≤ factor Γ a p :=
  (plaquette_flow Γ (angles a p)).choose_spec.1

theorem trace_le (M : Matrix N N ℂ) : |M.trace.re| ≤ √(Fintype.card N) * ‖M‖ := by
  have a := abs_real_inner_le_norm (1 : Matrix N N ℂ) M
  rw [inner_def,Matrix.conjTranspose_one,Matrix.one_mul] at a
  have b : ‖(1 : Matrix N N ℂ)‖ = √(Fintype.card N) := by
    rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,inner_def,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.trace_one]
    simp
  rwa [b] at a

include hS ha in
/-- The cost of a plaquette after two opposite moves. -/
theorem cost_pair {β : ℝ} (hb : 0 ≤ β) (g : G) {s : ℝ} (hs : |s| ≤ 1)
    (p : (Axis → ℤ) × Plane) (x : Cell → G) :
    cost R β p (slip Γ a S g s x) + cost R β p (slip Γ a S g (-s) x) - 2 * cost R β p x ≤
      β / Fintype.card N * s^2 * (‖Γ.X‖^2 * curl a p^2 +
        √(Fintype.card N) * factor Γ a p * around4 R p (fix x)) := by
  have c (y : Cell → G) : cost R β p y = β * (1 - R.trace ((grid unit).face p (fix y))) :=
    (cost_regauge R β p _ y).symm
  have d := ((plaquette_flow Γ (angles a p)).choose_spec.2 (links g p x) s hs).2
  change _ ≤ factor Γ a p * _ * _ at d
  rw [curl_angles,links_strain] at d
  rw [c,c,c,face_slip hS ha,face_slip hS ha,face_still (Γ := Γ) (a := a) g,R.invariant,R.invariant,
    R.invariant]
  set m := bent Γ (angles a p) (links g p x)
  set Q := R.ρ (m s) + R.ρ (m (-s)) - (2:ℝ) • R.ρ (m 0) with hQ
  set E := R.ρ (Γ.path (s * curl a p)) + R.ρ (Γ.path (-(s * curl a p))) -
    (2:ℝ) • (1 : Matrix N N ℂ) with hE
  have t : β * (1 - R.trace (m s)) + β * (1 - R.trace (m (-s))) - 2 * (β * (1 - R.trace (m 0))) =
      β / Fintype.card N * (-Q.trace.re) := by
    rw [hQ,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Complex.sub_re,Complex.add_re,
      Complex.real_smul,Complex.re_ofReal_mul]
    simp only [Colour.trace]
    ring
  have u : -Q.trace.re = -E.trace.re - (Q - E).trace.re := by
    have k := congrArg Complex.re (Matrix.trace_sub Q E)
    rw [Complex.sub_re] at k
    linarith only [k]
  have v := neg_le_of_abs_le (trace_le (Q - E))
  have w := Γ.energy (s * curl a p)
  have z := mul_le_mul_of_nonneg_left d (Real.sqrt_nonneg (Fintype.card N : ℝ))
  rw [t,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb (Nat.cast_nonneg _))
  rw [u]
  rw [← hE] at w
  have q : (s * curl a p * ‖Γ.X‖)^2 = s^2 * (‖Γ.X‖^2 * curl a p^2) := by ring
  rw [q] at w
  linarith only [v,w,z]

variable (R Γ a) in
/-- The error of the cost of the plaquettes in B under a move. -/
def drag (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) : ℝ :=
  ∑ p ∈ B, √(Fintype.card N) * factor Γ a p * around4 R p (fix x)

theorem around4_nonneg (p : (Axis → ℤ) × Plane) (y : Cell → G) : 0 ≤ around4 R p y := by
  unfold around4
  positivity

theorem drag_nonneg (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) : 0 ≤ drag R Γ a B x :=
  Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (factor_nonneg p))
    (around4_nonneg p _)

include hS ha in
/-- The load after two opposite moves. -/
theorem load_pair {β : ℝ} (hb : 0 ≤ β) (g : G) {s : ℝ} (hs : |s| ≤ 1)
    (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) :
    load R β B (slip Γ a S g s x) + load R β B (slip Γ a S g (-s) x) - 2 * load R β B x ≤
      β / Fintype.card N * s^2 * (‖Γ.X‖^2 * ∑ p ∈ B, curl a p^2 + drag R Γ a B x) := by
  unfold load drag
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => cost_pair hS ha hb g hs p x

variable (Γ a) in
/-- The largest increase of `drag` per unit of flow time. -/
def climb (B : Finset ((Axis → ℤ) × Plane)) : ℝ :=
  ∑ p ∈ B, √(Fintype.card N) * factor Γ a p *
    ((|a (edge p 0)| + |a (edge p 1)| + |a (edge p 2)| + |a (edge p 3)|) * ‖Γ.X‖)

include hS ha in
theorem drag_slip (g : G) (s : ℝ) (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) :
    drag R Γ a B (slip Γ a S g s x) ≤ drag R Γ a B x + climb Γ a B * |s| := by
  unfold drag climb
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have e (i : Cell) : ‖R.ρ (fix (slip Γ a S g s x) i) - 1‖ ≤
      ‖R.ρ (fix x i) - 1‖ + |s| * |a i| * ‖Γ.X‖ := by
    rw [fix_slip hS ha]
    refine (norm_mul_one R _ _).trans (add_le_add le_rfl ?_)
    rw [norm_conj_one,← abs_mul]
    exact Γ.lip _
  have c : 0 ≤ √(Fintype.card N) * factor Γ a p :=
    mul_nonneg (Real.sqrt_nonneg _) (factor_nonneg p)
  have t : around4 R p (fix (slip Γ a S g s x)) ≤ around4 R p (fix x) +
      (|a (edge p 0)| + |a (edge p 1)| + |a (edge p 2)| + |a (edge p 3)|) * ‖Γ.X‖ * |s| := by
    unfold around4
    linarith only [e (edge p 0),e (edge p 1),e (edge p 2),e (edge p 3)]
  exact (mul_le_mul_of_nonneg_left t c).trans_eq (by ring)

theorem drag_le (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) : drag R Γ a B x ≤
    ∑ p ∈ B, √(Fintype.card N) * factor Γ a p * (4 * (2 * √(Fintype.card N))) := by
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.sqrt_nonneg _) (factor_nonneg p))
  unfold around4
  linarith only [norm_sub_one_le R (fix x (edge p 0)),norm_sub_one_le R (fix x (edge p 1)),
    norm_sub_one_le R (fix x (edge p 2)),norm_sub_one_le R (fix x (edge p 3))]

theorem flat_drag (B : Finset ((Axis → ℤ) × Plane)) : Flat R 1 (drag R Γ a B) :=
  Flat.sum B fun p _ => (flat_around p).const_mul _

theorem around_cont [IsTopologicalGroup G] (p : (Axis → ℤ) × Plane) :
    Continuous fun x : Cell → G => around4 R p (fix x) := by
  have := R.cont
  have := fix_cont (G := G)
  unfold around4
  fun_prop

theorem drag_cont [IsTopologicalGroup G] (B : Finset ((Axis → ℤ) × Plane)) :
    Continuous (drag R Γ a B) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (around_cont p)

/-! ## The weighted sum after the move -/

variable {ψ : (Axis → ℤ) → ℝ} {W : Finset (Axis → ℤ)}

variable (R Γ a ψ W) in
/-- The error of the weighted sum under a move, per unit of flow time. -/
def blur (x : Cell → G) : ℝ :=
  ∑ v ∈ W, |ψ v| * (factor Γ a (v,plane12) * around4 R (v,plane12) (fix x))

variable (Γ a ψ W) in
/-- The part of the error which comes from the curvature of the flow. -/
def warp : ℝ := ∑ v ∈ W, |ψ v| * (Γ.bend * curl a (v,plane12)^2)

theorem flat_blur : Flat R 1 (blur R Γ a ψ W) :=
  Flat.sum W fun _ _ => ((flat_around _).const_mul _).const_mul _

theorem blur_cont [IsTopologicalGroup G] : Continuous (blur R Γ a ψ W) :=
  continuous_finsetSum _ fun v _ =>
    continuous_const.mul (continuous_const.mul (around_cont (v,plane12)))

theorem blur_nonneg (x : Cell → G) : 0 ≤ blur R Γ a ψ W x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (mul_nonneg (factor_nonneg _) (around4_nonneg _ _))

include hS ha in
/-- **The move shifts the weighted sum by a conjugate of the velocity.** -/
theorem field_slip (g : G) {s : ℝ} (hs : |s| ≤ 1) (x : Cell → G) :
    ‖field R ψ W (slip Γ a S g s x) - field R ψ W x -
        (s * ∑ v ∈ W, ψ v * curl a (v,plane12)) • orbit R Γ.X g‖ ≤
      |s| * blur R Γ a ψ W x + s^2 * warp Γ a ψ W := by
  let m (v : Axis → ℤ) := bent Γ (angles a (v,plane12)) (links g (v,plane12) x)
  let q (v : Axis → ℤ) : Matrix N N ℂ :=
    R.ρ (m v s) - R.ρ (m v 0) - (s * curl a (v,plane12)) • Γ.X
  have e : field R ψ W (slip Γ a S g s x) - field R ψ W x -
      (s * ∑ v ∈ W, ψ v * curl a (v,plane12)) • orbit R Γ.X g =
        ∑ v ∈ W, ψ v • (R.ρ g * q v * (R.ρ g)ᴴ) := by
    rw [field,field,Finset.mul_sum,Finset.sum_smul,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [face_slip hS ha,face_still (Γ := Γ) (a := a) g]
    simp only [q,m,orbit,map_mul,R.unitary,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub,
      smul_smul]
    congr 2
    ring
  rw [e,blur,warp,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_smul,WilsonFrobenius.norm_star,norm_left,Real.norm_eq_abs]
  have d := ((plaquette_flow Γ (angles a (v,plane12))).choose_spec.2 (links g (v,plane12) x) s
    hs).1
  change _ ≤ factor Γ a (v,plane12) * _ * _ at d
  rw [curl_angles,links_strain] at d
  have f := Γ.expand (s * curl a (v,plane12))
  have t : q v = (R.ρ (m v s) - R.ρ (m v 0) - (R.ρ (Γ.path (s * curl a (v,plane12))) - 1)) +
      (R.ρ (Γ.path (s * curl a (v,plane12))) - 1 - (s * curl a (v,plane12)) • Γ.X) := by
    simp only [q]
    abel
  have n : ‖q v‖ ≤ factor Γ a (v,plane12) * around4 R (v,plane12) (fix x) * |s| +
      Γ.bend * (s * curl a (v,plane12))^2 := by
    rw [t]
    exact (norm_add_le _ _).trans (add_le_add d f)
  refine (mul_le_mul_of_nonneg_left n (abs_nonneg _)).trans_eq ?_
  ring

end

/-! ## Means after the move -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {Γ : Flow R} {a : Cell → ℝ} {S : Finset Cell} {B : Finset ((Axis → ℤ) × Plane)}

variable (Γ a S B β) in
/-- The density of a move. -/
def density (g : G) (s : ℝ) (x : Cell → G) : ℝ :=
  Real.exp (load R β B x - load R β B (slip Γ a S g s x))

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem density_cont (g : G) (s : ℝ) : Continuous (density β Γ a S B g s) := by
  have := load_cont R β B
  have := slip_cont (Γ := Γ) (a := a) (S := S) g s
  unfold density
  fun_prop

theorem slip_mean (h : Limit R ν β P) (hS : ∀ e ∈ S, ¬Tree e)
    (hB : ∀ e ∈ S, around unit e ⊆ B) (g : G) (s : ℝ) {f : (Cell → G) → ℝ} (hf : Continuous f) :
    ∫ x, f (slip Γ a S g s x) * density β Γ a S B g s x ∂P = ∫ x, f x ∂P :=
  h.skew hB (push_cont g s) (fun x u => push_fill hS g s x u) ⟨f,hf⟩

/-- An observable after a move is the observable with the density of the opposite move. -/
theorem slip_back (h : Limit R ν β P) (hS : ∀ e ∈ S, ¬Tree e)
    (hB : ∀ e ∈ S, around unit e ⊆ B) (g : G) (s : ℝ) {f : (Cell → G) → ℝ} (hf : Continuous f) :
    ∫ x, f (slip Γ a S g s x) ∂P = ∫ x, f x * density β Γ a S B g (-s) x ∂P := by
  have k := slip_mean h hS hB (Γ := Γ) (a := a) g (-s) (f := fun x => f (slip Γ a S g s x))
    (hf.comp (slip_cont g s))
  rw [← k]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e := slip_slip hS (Γ := Γ) (a := a) g (-s) x
  rw [neg_neg] at e
  dsimp only
  rw [e]

/-- The mean square of the density of a move is the mean of the second difference of the load. -/
theorem density_mean (h : Limit R ν β P) (hS : ∀ e ∈ S, ¬Tree e)
    (hB : ∀ e ∈ S, around unit e ⊆ B) (g : G) (s : ℝ) :
    ∫ x, density β Γ a S B g (-s) x ^ 2 ∂P = ∫ x, Real.exp (load R β B
      (slip Γ a S g s (slip Γ a S g s x)) + load R β B x -
        2 * load R β B (slip Γ a S g s x)) ∂P := by
  have cl := load_cont R β B
  have cs := slip_cont (Γ := Γ) (a := a) (S := S) g s
  have e (x : Cell → G) : slip Γ a S g s (slip Γ a S g (-s) x) = x := by
    simpa only [neg_neg] using slip_slip hS (Γ := Γ) (a := a) g (-s) x
  have k1 := slip_mean h hS hB (Γ := Γ) (a := a) g (-s)
    (f := fun x => Real.exp (load R β B (slip Γ a S g s x) - load R β B x)) (by fun_prop)
  have k2 := slip_mean h hS hB (Γ := Γ) (a := a) g (-s)
    (f := fun x => Real.exp (load R β B (slip Γ a S g s (slip Γ a S g s x)) + load R β B x -
      2 * load R β B (slip Γ a S g s x))) (by fun_prop)
  rw [← k2]
  refine Eq.trans ?_ (k1.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [e,sq,density]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [density]
  rw [e,← Real.exp_add]
  congr 1
  ring

variable [Nonempty N]

/-- **The density of a move by angles a/√b has a bounded mean square at large β.** -/
theorem density_square (Γ : Flow R) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (hS : ∀ e ∈ S, ¬Tree e) (ha : ∀ e ∉ S, a e = 0) (hB : ∀ e ∈ S, around unit e ⊆ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (β : ℝ) (P : Measure (Cell → G)) (g : G) (s : ℝ), 0 < β →
      0 < s → s ≤ δ → s * √(β / Fintype.card N) = 1 → Limit R ν β P →
        ∫ x, density β Γ a S B g (-s) x ^ 2 ∂P ≤
          2 * Real.exp (‖Γ.X‖^2 * ∑ p ∈ B, curl a p^2) := by
  obtain ⟨C,hC,m⟩ := (flat_drag (R := R) (Γ := Γ) (a := a) B).mean (ν := ν) (by norm_num)
    (drag_cont B)
  set M := ∑ p ∈ B, √(Fintype.card N) * factor Γ a p * (4 * (2 * √(Fintype.card N))) with hM
  set c := climb Γ a B with hc
  -- the factor tends to one with the flow time
  have lim : Tendsto (fun s : ℝ => Real.exp (c * s) * (1 + Real.exp M * (C * s))) (𝓝 0)
      (𝓝 (Real.exp (c * 0) * (1 + Real.exp M * (C * 0)))) :=
    Continuous.tendsto (by fun_prop) 0
  have two : Real.exp (c * 0) * (1 + Real.exp M * (C * 0)) < 2 := by simp
  obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp (lim.eventually (gt_mem_nhds two))
  refine ⟨min (ε/2) 1,lt_min (half_pos hε) one_pos,min_le_right _ _,
    fun β P g s hb s0 hs unit' h => ?_⟩
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b0 : 0 < β / Fintype.card N := div_pos hb n0
  have s1 : |s| ≤ 1 := by
    rw [abs_of_pos s0]
    exact hs.trans (min_le_right _ _)
  have bs : β / Fintype.card N * s^2 = 1 := by
    calc β / Fintype.card N * s^2 = (√(β / Fintype.card N))^2 * s^2 := by
          rw [Real.sq_sqrt b0.le]
      _ = (s * √(β / Fintype.card N))^2 := by ring
      _ = 1 := by rw [unit',one_pow]
  have cd := drag_cont (R := R) (Γ := Γ) (a := a) B
  have cl := load_cont R β B
  have cs := slip_cont (Γ := Γ) (a := a) (S := S) g s
  set K := ‖Γ.X‖^2 * ∑ p ∈ B, curl a p^2
  have point (x : Cell → G) : Real.exp (load R β B (slip Γ a S g s (slip Γ a S g s x)) +
      load R β B x - 2 * load R β B (slip Γ a S g s x)) ≤
        Real.exp K * Real.exp (c * s) * (1 + Real.exp M * drag R Γ a B x) := by
    have p := load_pair (R := R) (Γ := Γ) hS ha hb.le g s1 B (slip Γ a S g s x)
    rw [slip_slip hS,bs,one_mul] at p
    have q := drag_slip (R := R) (Γ := Γ) hS ha g s B x
    rw [abs_of_pos s0] at q
    have d0 : 0 ≤ drag R Γ a B x := drag_nonneg B x
    have r : Real.exp (drag R Γ a B x) ≤ 1 + Real.exp M * drag R Γ a B x := by
      have u := Real.add_one_le_exp (-(drag R Γ a B x))
      have v : Real.exp (drag R Γ a B x) ≤ Real.exp M := Real.exp_le_exp.mpr (drag_le B x)
      have w : Real.exp (drag R Γ a B x) * Real.exp (-(drag R Γ a B x)) = 1 := by
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      have y := mul_le_mul_of_nonneg_left u (Real.exp_pos (drag R Γ a B x)).le
      have z := mul_le_mul_of_nonneg_right v d0
      rw [w] at y
      linarith only [y,z]
    calc _ ≤ Real.exp (K + (drag R Γ a B x + c * s)) :=
          Real.exp_le_exp.mpr (by linarith only [p,q])
      _ = Real.exp K * Real.exp (c * s) * Real.exp (drag R Γ a B x) := by
        rw [Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)
  rw [density_mean h hS hB]
  refine (integral_mono (cont_int (P := P) (by fun_prop)) (cont_int (P := P) (by fun_prop))
    point).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) (cont_int (by fun_prop)),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  have e := m β P hb h
  rw [pow_one] at e
  have e' : ∫ x, drag R Γ a B x ∂P ≤ C * s := by
    have i := integral_mono (cont_int (P := P) cd) (cont_int (P := P) cd.abs) fun x => le_abs_self _
    have f := mul_le_mul_of_nonneg_left e s0.le
    rw [← mul_assoc,unit',one_mul] at f
    linarith only [i,f]
  have near' := near (y := s) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos s0]
    linarith only [hs,min_le_left (ε/2) 1,hε])
  have g1 := mul_le_mul_of_nonneg_left e' (Real.exp_pos M).le
  calc Real.exp K * Real.exp (c * s) * (1 + Real.exp M * ∫ x, drag R Γ a B x ∂P) ≤
        Real.exp K * Real.exp (c * s) * (1 + Real.exp M * (C * s)) :=
        mul_le_mul_of_nonneg_left (by linarith only [g1]) (by positivity)
    _ = Real.exp K * (Real.exp (c * s) * (1 + Real.exp M * (C * s))) := by ring
    _ ≤ Real.exp K * 2 := mul_le_mul_of_nonneg_left near'.le (Real.exp_pos K).le
    _ = 2 * Real.exp K := mul_comm _ _

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
/-- The means of an observable and of its square. -/
theorem cauchy [IsProbabilityMeasure P] {f k : (Cell → G) → ℝ} (hf : Continuous f)
    (hk : Continuous k) :
    ∫ x, |f x| * k x ∂P ≤ √(∫ x, f x ^ 2 ∂P) * √(∫ x, k x ^ 2 ∂P) := by
  have a0 : 0 ≤ ∫ x, f x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have b0 : 0 ≤ ∫ x, k x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  rw [← Real.sqrt_mul a0]
  refine Real.le_sqrt_of_sq_le ?_
  set A := ∫ x, f x ^ 2 ∂P
  set D := ∫ x, k x ^ 2 ∂P
  set m := ∫ x, |f x| * k x ∂P
  -- a quadratic polynomial which is not negative
  have q (t : ℝ) : 0 ≤ A * t^2 - 2 * m * t + D := by
    have e : A * t^2 - 2 * m * t + D = ∫ x, (|f x| * t - k x)^2 ∂P := by
      have s (x : Cell → G) : (|f x| * t - k x)^2 =
          t^2 * f x ^ 2 - 2 * t * (|f x| * k x) + k x ^ 2 := by
        rw [sub_sq,mul_pow,sq_abs]
        ring
      simp only [s]
      rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
        integral_sub (cont_int (by fun_prop)) (cont_int (by fun_prop)),integral_const_mul,
        integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun x => sq_nonneg _
  rcases a0.eq_or_lt with h | h
  · rw [← h] at q ⊢
    have z : m = 0 := by
      by_contra n
      have u := q ((D+1) / (2 * m))
      have v : 2 * m * ((D+1) / (2 * m)) = D + 1 := by field_simp
      rw [v] at u
      linarith only [u]
    rw [z]
    simp
  have u := q (m / A)
  have v : A * (m/A)^2 - 2 * m * (m/A) + D = D - m^2/A := by
    field_simp
    ring
  rw [v] at u
  have w := (div_le_iff₀ h).mp (sub_nonneg.mp u)
  linarith only [w]

/-- **A lower bound for the variance, uniform at large β.** Here `net` is a finite set of group
elements whose conjugates of X point in all directions of the orbit. The bound depends on the
angles a only through ∑ (curl a)². -/
theorem variance (Γ : Flow R) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (hS : ∀ e ∈ S, ¬Tree e) (ha : ∀ e ∉ S, a e = 0) (hB : ∀ e ∈ S, around unit e ⊆ B)
    {ψ : (Axis → ℤ) → ℝ} {W : Finset (Axis → ℤ)}
    (pos : 0 < ∑ v ∈ W, ψ v * curl a (v,plane12)) {net : Finset G}
    (hJ : ∀ h, ∃ g ∈ net, ‖Γ.X‖^2 / 2 ≤ ⟪orbit R Γ.X h,orbit R Γ.X g⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (β : ℝ) (P : Measure (Cell → G)) (s c : ℝ), 0 < β → 0 < s → s ≤ δ →
      s * √(β / Fintype.card N) = 1 → Limit R ν β P →
        ‖Γ.X‖^2 / 4 ≤ (net.card * √(2 * Real.exp (‖Γ.X‖^2 * ∑ p ∈ B, curl a p^2)) + 1) *
          √(∫ x, (probe R ψ W Γ.X (√(β / Fintype.card N) *
            (∑ v ∈ W, ψ v * curl a (v,plane12))⁻¹) x - c)^2 ∂P) := by
  classical
  obtain ⟨δ,hδ,δ1,dens⟩ := density_square Γ ν hS ha hB
  obtain ⟨C,hC,m⟩ := (flat_blur (R := R) (Γ := Γ) (a := a) (ψ := ψ) (W := W)).mean (ν := ν)
    (by norm_num) blur_cont
  set P2 := ∑ v ∈ W, ψ v * curl a (v,plane12) with hP2
  set L := ‖Γ.X‖ with hL
  have L0 : 0 < L := Γ.speed
  set w := warp Γ a ψ W with hw
  have w0 : 0 ≤ w := Finset.sum_nonneg fun v _ => mul_nonneg (abs_nonneg _)
    (mul_nonneg Γ.bend_nonneg (sq_nonneg _))
  -- the total error is linear in the flow time
  set D := L * (P2⁻¹ * (C + w)) with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨min δ (L^2 / (4 * (D + 1))),lt_min hδ (by positivity),
    fun β P s c hb s0 hs unit' h => ?_⟩
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b := β / Fintype.card N with hbd
  have b0 : 0 < b := div_pos hb n0
  have r0 : 0 < √b := Real.sqrt_pos.mpr b0
  have s1 : |s| ≤ 1 := by
    rw [abs_of_pos s0]
    exact hs.trans ((min_le_left _ _).trans δ1)
  set A := probe R ψ W Γ.X (√b * P2⁻¹) with hA
  have cA : Continuous A := probe_cont R ψ W Γ.X _
  have cb := blur_cont (R := R) (Γ := Γ) (a := a) (ψ := ψ) (W := W)
  set V := ∫ x, (A x - c)^2 ∂P
  have cs (g : G) := slip_cont (Γ := Γ) (a := a) (S := S) g s
  -- one direction raises the observable
  have point (x : Cell → G) : L^2 / 2 ≤ ∑ g ∈ net, |A (slip Γ a S g s x) - c| + |A x - c| +
      L * (P2⁻¹ * (blur R Γ a ψ W x + s * w)) := by
    obtain ⟨k,hk⟩ := hull_step R Γ.X ((√b * P2⁻¹) • field R ψ W x)
    obtain ⟨g,hg,far⟩ := hJ k
    have up := hk (orbit R Γ.X g)
    have lip := (abs_le.mp (hull_lip R Γ.X ((√b * P2⁻¹) • field R ψ W (slip Γ a S g s x))
      ((√b * P2⁻¹) • field R ψ W x + orbit R Γ.X g))).1
    have e : (√b * P2⁻¹) • field R ψ W (slip Γ a S g s x) -
        ((√b * P2⁻¹) • field R ψ W x + orbit R Γ.X g) = (√b * P2⁻¹) •
          (field R ψ W (slip Γ a S g s x) - field R ψ W x - (s * P2) • orbit R Γ.X g) := by
      have o : √b * P2⁻¹ * (s * P2) = 1 := by
        calc √b * P2⁻¹ * (s * P2) = (s * √b) * (P2⁻¹ * P2) := by ring
          _ = 1 := by rw [unit',inv_mul_cancel₀ pos.ne',one_mul]
      rw [smul_sub,smul_sub,smul_smul,o,one_smul]
      abel
    have n : ‖(√b * P2⁻¹) • field R ψ W (slip Γ a S g s x) -
        ((√b * P2⁻¹) • field R ψ W x + orbit R Γ.X g)‖ ≤ P2⁻¹ * (blur R Γ a ψ W x + s * w) := by
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left (field_slip hS ha g s1 x) (by positivity)).trans_eq ?_
      rw [abs_of_pos s0]
      calc √b * P2⁻¹ * (s * blur R Γ a ψ W x + s^2 * warp Γ a ψ W) =
            (s * √b) * (P2⁻¹ * (blur R Γ a ψ W x + s * warp Γ a ψ W)) := by ring
        _ = _ := by rw [unit',one_mul]
    have n' := mul_le_mul_of_nonneg_left n L0.le
    have one : |A (slip Γ a S g s x) - c| ≤ ∑ g ∈ net, |A (slip Γ a S g s x) - c| :=
      Finset.single_le_sum (f := fun g => |A (slip Γ a S g s x) - c|)
        (fun _ _ => abs_nonneg _) hg
    have t1 := le_abs_self (A (slip Γ a S g s x) - c)
    have t2 := neg_le_abs (A x - c)
    have d1 : A (slip Γ a S g s x) = hull R Γ.X ((√b * P2⁻¹) • field R ψ W (slip Γ a S g s x)) :=
      rfl
    have d2 : A x = hull R Γ.X ((√b * P2⁻¹) • field R ψ W x) := rfl
    rw [← d1] at lip
    rw [← d2] at up
    linarith only [up,far,lip,n',one,t1,t2]
  -- take the mean
  have i1 (g : G) : Integrable (fun x => |A (slip Γ a S g s x) - c|) P :=
    cont_int (((cA.comp (cs g)).sub continuous_const).abs)
  have i2 : Integrable (fun x => |A x - c|) P := cont_int (by fun_prop)
  have i3 : Integrable (fun x => L * (P2⁻¹ * (blur R Γ a ψ W x + s * w))) P :=
    cont_int (by fun_prop)
  have mean := integral_mono (integrable_const (L^2/2))
    (((integrable_finsetSum net fun g _ => i1 g).add i2).add i3) point
  have split : ∫ x, (∑ g ∈ net, |A (slip Γ a S g s x) - c| + |A x - c| +
      L * (P2⁻¹ * (blur R Γ a ψ W x + s * w))) ∂P =
        ∑ g ∈ net, ∫ x, |A (slip Γ a S g s x) - c| ∂P + ∫ x, |A x - c| ∂P +
          L * (P2⁻¹ * (∫ x, blur R Γ a ψ W x ∂P + s * w)) := by
    have j : Integrable (fun x => ∑ g ∈ net, |A (slip Γ a S g s x) - c|) P :=
      integrable_finsetSum net fun g _ => i1 g
    have j' : Integrable (fun x => ∑ g ∈ net, |A (slip Γ a S g s x) - c| + |A x - c|) P := j.add i2
    rw [integral_add j' i3,integral_add j i2,integral_finsetSum net fun g _ => i1 g,
      integral_const_mul,integral_const_mul,integral_add (cont_int cb) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  have mean' : L^2/2 ≤ ∑ g ∈ net, ∫ x, |A (slip Γ a S g s x) - c| ∂P + ∫ x, |A x - c| ∂P +
      L * (P2⁻¹ * (∫ x, blur R Γ a ψ W x ∂P + s * w)) := by
    have l : ∫ _x : Cell → G, L^2/2 ∂P = L^2/2 := by
      rw [integral_const,probReal_univ,one_smul]
    rw [← l,← split]
    exact mean
  set K := 2 * Real.exp (L^2 * ∑ p ∈ B, curl a p^2)
  have each (g : G) : ∫ x, |A (slip Γ a S g s x) - c| ∂P ≤ √V * √K := by
    have k := slip_back h hS hB (Γ := Γ) (a := a) g s (f := fun x => |A x - c|) (by fun_prop)
    rw [k]
    refine (cauchy (P := P) (f := fun x => A x - c) (by fun_prop) (density_cont g (-s))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (dens β P g s hb s0 (hs.trans (min_le_left _ _)) unit' h)) (Real.sqrt_nonneg _)
  have self : ∫ x, |A x - c| ∂P ≤ √V := by
    have k := cauchy (P := P) (f := fun x => A x - c) (k := fun _ => 1) (by fun_prop)
      continuous_const
    simpa using k
  have all := Finset.sum_le_card_nsmul net _ _ fun g _ => each g
  rw [nsmul_eq_mul] at all
  have e := m β P hb h
  rw [pow_one] at e
  have e' : ∫ x, blur R Γ a ψ W x ∂P ≤ C * s := by
    have i := integral_mono (cont_int (P := P) cb) (cont_int (P := P) cb.abs)
      fun x => le_abs_self _
    have f := mul_le_mul_of_nonneg_left e s0.le
    rw [← mul_assoc,unit',one_mul] at f
    linarith only [i,f]
  have rest : L * (P2⁻¹ * (∫ x, blur R Γ a ψ W x ∂P + s * w)) ≤ L^2/4 := by
    have q : L * (P2⁻¹ * (∫ x, blur R Γ a ψ W x ∂P + s * w)) ≤ D * s := by
      have : L * (P2⁻¹ * (∫ x, blur R Γ a ψ W x ∂P + s * w)) ≤ L * (P2⁻¹ * (C * s + s * w)) := by
        have p := inv_pos.mpr pos
        gcongr
      refine this.trans_eq ?_
      rw [hD]
      ring
    have q' : s * (4 * (D + 1)) ≤ L^2 :=
      (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_right _ _))
    nlinarith only [q,q',s0]
  have fin : (net.card * √K + 1) * √V = net.card * (√V * √K) + √V := by ring
  rw [fin]
  linarith only [mean',all,self,rest]

end

end
end Theory.WilsonVariance
