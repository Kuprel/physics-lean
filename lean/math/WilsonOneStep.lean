import math.WilsonAxialForm
import math.WilsonWords

/-!
# The exact one-step inequality in the axial gauge

Let Ψ be a function of the matrices of finitely many spatial links of one time slice which is
affine in every matrix. In the axial gauge the links of two neighbouring slices have the joint
weight of `math.WilsonHarmonic`. This gives

  2 E ‖Ψ(z₁)‖² ≤ E ⟪Ψ(z₁ + ω),Ψ(z₀ + ω)⟫ + E ⟪Ψ(z₁),Ψ(z₀)⟫

for the same Gaussian noise ω in both slices (`Limit.noise_step`). The noise term is kept as it is.
-/

set_option autoImplicit false

namespace Theory.WilsonLoom
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud
open Theory.WilsonHarmonic Theory.WilsonWords Theory.WilsonGaussian Theory.WilsonCurrent
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable {ι : Type} [Fintype ι] {V : Type} [NormedAddCommGroup V] {E : Type}
  [NormedAddCommGroup E]

theorem _root_.Theory.WilsonCloud.Mild.shift {f : (ι → V) → E} (h : Mild f) (u : ι → V) :
    Mild fun x => f (u + x) := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨c.comp (continuous_const.add continuous_id),C * Real.exp (a * ∑ i, ‖u i‖),a,
    by positivity,ha,fun x => (k _).trans ?_⟩
  rw [mul_assoc,← Real.exp_add,← mul_add,← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => norm_add_le _ _) ha)) hC

/-- Exponential growth in the noise, uniformly in a parameter. -/
def Even {X : Type} (F : X → (ι → V) → E) : Prop :=
  ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ x y, ‖F x y‖ ≤ C * Real.exp (a * ∑ i, ‖y i‖)

theorem Even.shift {X : Type} [TopologicalSpace X] [CompactSpace X] {f : (ι → V) → E}
    (h : Mild f) {u : X → ι → V} (cu : Continuous u) : Even fun x y => f (u x + y) := by
  obtain ⟨_,C,a,hC,ha,k⟩ := h
  have cs : Continuous fun x => ∑ i, ‖u x i‖ :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp cu).norm
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn cs.continuousOn
  refine ⟨C * Real.exp (a * B),a,by positivity,ha,fun x y => (k _).trans ?_⟩
  rw [mul_assoc,← Real.exp_add,← mul_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha)) hC
  refine (Finset.sum_le_sum fun i _ => norm_add_le (u x i) (y i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add_left ((le_abs_self _).trans (hB x trivial)) _

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ}

theorem Even.bound_int (hb : 0 < b) (C a : ℝ) :
    Integrable (fun y : ι → V => C * Real.exp (a * ∑ i, ‖y i‖)) (cloudy ι V b) := by
  have := cloud_prob (V := V) hb
  simp only [Finset.mul_sum,Real.exp_sum]
  exact (Integrable.fintype_prod fun _ => cloud_exp hb a).const_mul C

/-- Means over the noise are continuous in the parameter. -/
theorem Even.cont [NormedSpace ℝ E] [SecondCountableTopologyEither (ι → V) E] {X : Type}
    [TopologicalSpace X] [FirstCountableTopology X] {F : X → (ι → V) → E} (h : Even F)
    (hb : 0 < b) (c1 : ∀ x, Continuous (F x)) (c2 : ∀ y, Continuous fun x => F x y) :
    Continuous fun x => ∫ y, F x y ∂cloudy ι V b := by
  obtain ⟨C,a,_,_,k⟩ := h
  exact continuous_of_dominated (fun x => (c1 x).aestronglyMeasurable)
    (fun x => Eventually.of_forall (k x)) (Even.bound_int hb C a) (Eventually.of_forall c2)

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : ℝ}

omit [Fintype ι] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Affine in every coordinate. -/
def Lines (Ψ : (ι → V) → F) : Prop :=
  ∀ i x, ∃ (c : F) (L : V →ₗ[ℝ] F), ∀ z, Ψ (Function.update x i z) = c + L z

theorem Lines.mean (hb : 0 < b) {Ψ : (ι → V) → F} (a : Lines Ψ) (m : Mild Ψ) (u : ι → V) (D : F) :
    ∫ x, ⟪D,Ψ (u + x)⟫_ℝ ∂cloudy ι V b = ⟪D,Ψ u⟫_ℝ := by
  have hp := cloudy_prob (ι := ι) (V := V) hb
  have mu : Mild fun x => ⟪D,Ψ (u + x)⟫_ℝ := (Mild.const D).inner (m.shift u)
  rw [drop_all hb ∅ mu fun i _ x => ?_]
  · simp only [mask_empty,add_zero]
    simp
  obtain ⟨c,L,e⟩ := a i (u + x)
  refine ⟨⟪D,c + L (u i)⟫_ℝ,{ toFun := fun z => ⟪D,L z⟫_ℝ
                              map_add' := fun y z => by rw [map_add,inner_add_right]
                              map_smul' := fun r z => by
                                rw [map_smul,real_inner_smul_right]; rfl },fun z => ?_⟩
  have s : u + Function.update x i z = Function.update (u + x) i (u i + z) := by
    funext j
    by_cases k : j = i
    · subst k; simp
    simp [Function.update_of_ne k]
  change ⟪D,Ψ (u + Function.update x i z)⟫_ℝ = _ + ⟪D,L z⟫_ℝ
  rw [s,e,map_add,← inner_add_right,add_assoc]

omit [DecidableEq ι] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [InnerProductSpace ℝ F] in
omit [InnerProductSpace ℝ V] in
theorem mild_tame {Ψ : (ι → V) → F} (m : Mild Ψ) : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
    Tame C a fun U : PiLp 2 fun _ : ι => V => Ψ (WithLp.ofLp U) := by
  obtain ⟨_,C,a,hC,ha,k⟩ := m
  refine ⟨C,a * Fintype.card ι,hC,by positivity,fun U => (k _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha)) hC
  refine (Finset.sum_le_sum fun i _ => PiLp.norm_apply_le U i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem Lines.harmonic [FiniteDimensional ℝ F] (hb : 0 < b) {Ψ : (ι → V) → F} (l : Lines Ψ)
    (m : Mild Ψ) : Harmonic b fun U : PiLp 2 fun _ : ι => V => Ψ (WithLp.ofLp U) := by
  intro U
  obtain ⟨C,a,hC,ha,t⟩ := mild_tame m
  have c : Continuous fun U : PiLp 2 fun _ : ι => V => Ψ (WithLp.ofLp U) :=
    m.1.comp (PiLp.continuous_ofLp 2 _)
  refine ext_inner_left ℝ fun D => ?_
  rw [← integral_inner (shift_int t c hC ha hb U)]
  simp only [inner_smul_right]
  rw [cloud_split hb fun n => ⟪D,Ψ (WithLp.ofLp (U + n))⟫_ℝ]
  exact congrArg _ (l.mean hb m _ D)

/-- The correlation of Ψ at two points that receive the same noise. -/
def echo (b : ℝ) (Ψ : (ι → V) → F) (u v : ι → V) : ℝ :=
  ∫ x, ⟪Ψ (u + x),Ψ (v + x)⟫_ℝ ∂cloudy ι V b

omit [DecidableEq ι] in
theorem noise_echo (hb : 0 < b) (Ψ : (ι → V) → F) (U W : PiLp 2 fun _ : ι => V) :
    noise b (fun U : PiLp 2 fun _ : ι => V => Ψ (WithLp.ofLp U)) U W =
      mass (PiLp 2 fun _ : ι => V) b * echo b Ψ (WithLp.ofLp U) (WithLp.ofLp W) :=
  cloud_split hb fun n => ⟪Ψ (WithLp.ofLp (U + n)),Ψ (WithLp.ofLp (W + n))⟫_ℝ

omit [DecidableEq ι] in
theorem echo_cont {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    (hb : 0 < b) {Ψ : (ι → V) → F} (m : Mild Ψ) {u v : X → ι → V} (cu : Continuous u)
    (cv : Continuous v) : Continuous fun x => echo b Ψ (u x) (v x) := by
  have c := m.1
  refine Even.cont (F := fun x y => ⟪Ψ (u x + y),Ψ (v x + y)⟫_ℝ) ?_ hb
    (fun x => by fun_prop) (fun y => by fun_prop)
  obtain ⟨C,a,hC,ha,k⟩ := Even.shift m cu
  obtain ⟨C',a',hC',ha',k'⟩ := Even.shift m cv
  refine ⟨C*C',a+a',by positivity,by positivity,fun x y => ?_⟩
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (k x y) (k' x y) (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [add_mul,Real.exp_add]
  ring

end

/-! ## Two slices -/

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrices of the links g. -/
def look (R : Colour G N) (g : ι → Cell) (z : Cell → G) : ι → Matrix N N ℂ :=
  fun i => R.ρ (z (g i))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Fintype ι] [DecidableEq ι] in
theorem look_cont (g : ι → Cell) : Continuous (look R g) := by
  have cρ := R.cont
  exact continuous_pi fun i => cρ.comp (continuous_apply (g i))

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [DecidableEq ι] in
theorem agree_look {g : ι → Cell} (gi : Function.Injective g) (β : ℝ) (a b : Cell → G) :
    Real.exp (β * agree R (Finset.univ.image g) a b) =
      Real.exp (β * (1 + 2 * Fintype.card ι)) * Real.exp (-(β / Fintype.card N / 2) *
        ‖(WithLp.toLp 2 (look R g a) : PiLp 2 fun _ : ι => Matrix N N ℂ) -
          WithLp.toLp 2 (look R g b)‖^2) := by
  have n0 : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Real.exp_add,agree,Finset.sum_image gi.injOn,PiLp.norm_sq_eq_of_L2]
  congr 1
  have e (i : ι) : R.trace (a (g i) * (b (g i))⁻¹) =
      1 - ‖R.ρ (a (g i)) - R.ρ (b (g i))‖^2 / (2 * Fintype.card N) := by
    rw [← cost_norm]
    ring
  simp only [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  change _ = _ + -(β / Fintype.card N / 2) * ∑ i, ‖R.ρ (a (g i)) - R.ρ (b (g i))‖^2
  field_simp
  ring

/-- **The exact one-step inequality.** -/
theorem _root_.Theory.WilsonVacuum.Limit.noise_step (h : Limit R ν β P) (hb : 0 < β)
    {g : ι → Cell} (gi : Function.Injective g) (hg : ∀ i, (g i).1 0 = 1 ∧ (g i).2 ≠ 0)
    {Ψ : (ι → Matrix N N ℂ) → F} (m : Mild Ψ) (l : Lines Ψ) :
    2 * ∫ z, ‖Ψ (look R g z)‖^2 ∂P.map axial ≤
      ∫ z, echo (β / Fintype.card N) Ψ (look R g z) (look R g (fold z)) ∂P.map axial +
        ∫ z, ⟪Ψ (look R g z),Ψ (look R g (fold z))⟫_ℝ ∂P.map axial := by
  classical
  have := h.prob
  have := h.axial_prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b0 : 0 < β / Fintype.card N := div_pos hb n0
  let b := β / Fintype.card N
  have cΨ := m.1
  have cu := look_cont (R := R) g
  have cv := fold_cont (G := G)
  have ca := axial_cont (G := G)
  let D : Finset Cell := Finset.univ.image g
  let q (x y : Cell → G) : ℝ := echo b Ψ (look R g x) (look R g y) -
    ⟪Ψ (look R g x),Ψ (look R g y)⟫_ℝ - ‖Ψ (look R g x) - Ψ (look R g y)‖^2
  have ce : Continuous fun p : (Cell → G) × (Cell → G) =>
      echo b Ψ (look R g p.1) (look R g p.2) :=
    echo_cont b0 m (cu.comp continuous_fst) (cu.comp continuous_snd)
  have cq : Continuous fun p : (Cell → G) × (Cell → G) => q p.1 p.2 := by
    refine (ce.sub ?_).sub ?_ <;> fun_prop
  have hD : ∀ e ∈ D, e.1 0 = 1 ∧ e.2 ≠ 0 := fun e he => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hg i
  have rl (x y : Cell → G) (k : ∀ e ∈ D, x e = y e) : look R g x = look R g y :=
    funext fun i => congrArg R.ρ (k _ (Finset.mem_image_of_mem g (Finset.mem_univ i)))
  have rq : Reads D q := fun x x' y y' s t => by
    simp only [q]
    rw [rl x x' s,rl y y' t]
  have main : 0 ≤ ∫ z, q z (fold z) ∂P.map axial := by
    obtain ⟨f,nb,hf,t⟩ := h.axial_tends
    refine ge_of_tendsto (t _ (cq.comp (continuous_id.prodMk cv))) ?_
    filter_upwards [hf (eventually_ge_atTop (D.sup size))] with n hn
    obtain ⟨c,w,K,hc,cw,pw,sK,k⟩ := cut_form (L := 2*n+1+1) (H := n+1) R ν (by omega) (by omega)
      hb.le (E := D) hD (wrap_injOn hn)
    refine le_of_le_of_eq ?_ (k D q (fun e he => ⟨(hD e he).2,(hD e he).1.ge,fits hn he⟩) rq cq).symm
    refine mul_nonneg hc.le ?_
    let μ := Measure.pi fun _ : Link (2*n+1+1) => ν
    let Φ (x : Link (2*n+1+1) → G) : PiLp 2 fun _ : ι => Matrix N N ℂ :=
      WithLp.toLp 2 (look R g (axial (unroll (2*n+1+1) x)))
    have co := unroll_cont (G := G) (2*n+1+1)
    have cΦ : Continuous Φ := (PiLp.continuous_toLp 2 _).comp (cu.comp (ca.comp co))
    obtain ⟨C,a,hC,ha,tm⟩ := mild_tame m
    have c' : Continuous fun U : PiLp 2 fun _ : ι => Matrix N N ℂ => Ψ (WithLp.ofLp U) :=
      cΨ.comp (PiLp.continuous_ofLp 2 _)
    have s := step μ b0 cw sK cΦ c' tm hC ha (l.harmonic b0 m)
    have m0 : 0 < mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b := mass_pos b0
    have cW := weight_cont b cw sK cΦ
    have cp : Continuous fun p : (Link (2*n+1+1) → G) × (Link (2*n+1+1) → G) =>
        ((axial (unroll (2*n+1+1) p.1),axial (unroll (2*n+1+1) p.2)) : (Cell → G) × (Cell → G)) :=
      (ca.comp (co.comp continuous_fst)).prodMk (ca.comp (co.comp continuous_snd))
    have e (p : (Link (2*n+1+1) → G) × (Link (2*n+1+1) → G)) : w p.1 * w p.2 *
        (q (axial (unroll _ p.1)) (axial (unroll _ p.2)) *
          (Real.exp (β * agree R D (axial (unroll _ p.1)) (axial (unroll _ p.2))) *
            Real.exp (K p.1 p.2))) = Real.exp (β * (1 + 2 * Fintype.card ι)) *
              (weight b w K Φ p * q (axial (unroll _ p.1)) (axial (unroll _ p.2))) := by
      rw [agree_look gi]
      simp only [weight,Φ,b]
      ring
    simp only [e]
    rw [integral_const_mul]
    refine mul_nonneg (Real.exp_pos _).le ?_
    refine le_of_mul_le_mul_left ?_ m0
    rw [mul_zero]
    have i1 : Integrable (fun p => weight b w K Φ p *
        (noise b (fun U : PiLp 2 fun _ : ι => Matrix N N ℂ => Ψ (WithLp.ofLp U)) (Φ p.1) (Φ p.2) -
          mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b *
            ⟪Ψ (WithLp.ofLp (Φ p.1)),Ψ (WithLp.ofLp (Φ p.2))⟫_ℝ)) (μ.prod μ) := by
      refine compact_int μ (cW.mul (Continuous.sub ?_ ?_))
      · have e : (fun p : (Link (2*n+1+1) → G) × (Link (2*n+1+1) → G) =>
            noise b (fun U : PiLp 2 fun _ : ι => Matrix N N ℂ => Ψ (WithLp.ofLp U)) (Φ p.1)
              (Φ p.2)) = fun p => mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b *
                echo b Ψ (WithLp.ofLp (Φ p.1)) (WithLp.ofLp (Φ p.2)) :=
          funext fun p => noise_echo b0 Ψ _ _
        rw [e]
        exact continuous_const.mul (ce.comp cp)
      exact continuous_const.mul ((c'.comp (cΦ.comp continuous_fst)).inner
        (c'.comp (cΦ.comp continuous_snd)))
    have i2 : Integrable (fun p => weight b w K Φ p *
        ‖Ψ (WithLp.ofLp (Φ p.1)) - Ψ (WithLp.ofLp (Φ p.2))‖^2) (μ.prod μ) :=
      compact_int μ (cW.mul (((c'.comp (cΦ.comp continuous_fst)).sub
        (c'.comp (cΦ.comp continuous_snd))).norm.pow 2))
    have r : mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b * ∫ p, weight b w K Φ p *
        q (axial (unroll _ p.1)) (axial (unroll _ p.2)) ∂μ.prod μ =
          ∫ p, weight b w K Φ p *
            (noise b (fun U : PiLp 2 fun _ : ι => Matrix N N ℂ => Ψ (WithLp.ofLp U)) (Φ p.1)
              (Φ p.2) - mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b *
                ⟪Ψ (WithLp.ofLp (Φ p.1)),Ψ (WithLp.ofLp (Φ p.2))⟫_ℝ) ∂μ.prod μ -
          mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b * ∫ p, weight b w K Φ p *
            ‖Ψ (WithLp.ofLp (Φ p.1)) - Ψ (WithLp.ofLp (Φ p.2))‖^2 ∂μ.prod μ := by
      rw [← integral_const_mul,← integral_const_mul,← integral_sub i1 (i2.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [noise_echo (b := b) b0]
      simp only [q,Φ]
      ring
    rw [r]
    exact sub_nonneg.mpr s
  have c1 : Continuous fun z : Cell → G => Ψ (look R g z) := cΨ.comp cu
  have c2 : Continuous fun z : Cell → G => Ψ (look R g (fold z)) := c1.comp cv
  have c3 : Continuous fun z : Cell → G => echo b Ψ (look R g z) (look R g (fold z)) :=
    ce.comp (continuous_id.prodMk cv)
  have i1 : Integrable (fun z => echo b Ψ (look R g z) (look R g (fold z))) (P.map axial) :=
    cont_int c3
  have i2 : Integrable (fun z => ⟪Ψ (look R g z),Ψ (look R g (fold z))⟫_ℝ) (P.map axial) :=
    cont_int (c1.inner c2)
  have i3 : Integrable (fun z => ‖Ψ (look R g z)‖^2) (P.map axial) := cont_int (c1.norm.pow 2)
  have i4 : Integrable (fun z => ‖Ψ (look R g (fold z))‖^2) (P.map axial) :=
    cont_int (c2.norm.pow 2)
  have sw := h.fold_swap hb.le (S := D) (fun e he => ⟨(hD e he).2,(hD e he).1.ge⟩)
    (q := fun x _ => ‖Ψ (look R g x)‖^2) ((c1.norm.pow 2).comp continuous_fst)
    (fun x x' y y' s _ => by dsimp only; rw [rl x x' s])
  have t : ∫ z, q z (fold z) ∂P.map axial =
      ∫ z, echo b Ψ (look R g z) (look R g (fold z)) ∂P.map axial +
        ∫ z, ⟪Ψ (look R g z),Ψ (look R g (fold z))⟫_ℝ ∂P.map axial -
          (∫ z, ‖Ψ (look R g z)‖^2 ∂P.map axial +
            ∫ z, ‖Ψ (look R g (fold z))‖^2 ∂P.map axial) := by
    have i5 : Integrable (fun z => echo b Ψ (look R g z) (look R g (fold z)) +
        ⟪Ψ (look R g z),Ψ (look R g (fold z))⟫_ℝ) (P.map axial) := i1.add i2
    have i6 : Integrable (fun z => ‖Ψ (look R g z)‖^2 + ‖Ψ (look R g (fold z))‖^2)
        (P.map axial) := i3.add i4
    rw [← integral_add i1 i2,← integral_add i3 i4,← integral_sub i5 i6]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [q]
    rw [norm_sub_sq_real]
    ring
  rw [t] at main
  change _ ≤ ∫ z, echo b Ψ (look R g z) (look R g (fold z)) ∂P.map axial + _
  linarith only [main,sw]

end

end
end Theory.WilsonLoom
