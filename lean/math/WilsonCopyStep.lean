import math.WilsonCopies

/-!
# The one-step inequality with independent copies of the noise

The weight exp(b Re tr x y*) of a link is the product of n equal factors with b/n. So n copies of
the link can get independent noise, which is n times as strong. A function of the n copies which is
affine in every copy, such as a matrix element of ρ(g)⊗ⁿ, then satisfies the exact one-step
inequality (`Limit.copy_step`, `Limit.copy_chain`). A link is repeated n times by a map g with
fibres of size n (`Evenly`).

A limit depends on the representation in the action only through its normalized trace
(`Limit.recolour`). A slot does not change this trace (`hold_trace`), so a limit for ρ is also a
limit for the representation J ∘ ρ on a larger space.
-/

set_option autoImplicit false

namespace Theory.WilsonCopies
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud
open Theory.WilsonHarmonic Theory.WilsonWords Theory.WilsonGaussian Theory.WilsonCurrent
open Theory.WilsonRail Theory.WilsonLoom
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The action in a larger space -/

section
variable {N I : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I]

/-- A slot multiplies the trace by the ratio of the dimensions. -/
theorem slot_trace (J : Slot N I) (Y : Matrix N N ℂ) :
    (Fintype.card N : ℂ) * (J Y).trace = Fintype.card I * Y.trace := by
  let f : Matrix N N ℂ →ₗ[ℂ] ℂ := Matrix.traceLinearMap I ℂ ℂ ∘ₗ J.toAlgHom.toLinearMap
  have comm (X Y : Matrix N N ℂ) : f (X * Y) = f (Y * X) := by
    change (J (X * Y)).trace = (J (Y * X)).trace
    rw [map_mul,map_mul,Matrix.trace_mul_comm]
  let o : N := Classical.arbitrary N
  let c := f (Matrix.single o o 1)
  have s (i j : N) : f (Matrix.single i j 1) = if i = j then c else 0 := by
    have e : Matrix.single i j (1:ℂ) = Matrix.single i o 1 * Matrix.single o j 1 := by simp
    rw [e,comm]
    split_ifs with k
    · subst k
      simp [c]
    rw [Matrix.single_mul_single_of_ne (h := Ne.symm k),map_zero]
  have key (Y : Matrix N N ℂ) : f Y = c * Y.trace := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    have e (i j : N) : Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1:ℂ) := by simp
    simp only [map_sum,e,map_smul,s,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,Matrix.trace,Matrix.diag_apply]
    rw [← Finset.sum_mul,mul_comm]
  have one : (Fintype.card I : ℂ) = c * Fintype.card N := by
    have a := key 1
    have b : f 1 = Fintype.card I := by
      change (J 1).trace = _
      rw [map_one,Matrix.trace_one]
    rwa [b,Matrix.trace_one] at a
  change (Fintype.card N : ℂ) * f Y = _
  rw [key,one]
  ring

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The representation J ∘ ρ. -/
def hold (J : Slot N I) (R : Colour G N) : Colour G I where
  ρ := (J : Matrix N N ℂ →* Matrix I I ℂ).comp R.ρ
  cont := (slot_cont J).comp R.cont
  unitary g := by
    change J (R.ρ g⁻¹) = (J (R.ρ g))ᴴ
    rw [R.unitary]
    exact map_star J _

omit [Nonempty N] in
theorem hold_apply (J : Slot N I) (R : Colour G N) (g : G) : (hold J R).ρ g = J (R.ρ g) := rfl

/-- A slot does not change the normalized trace. -/
theorem hold_trace [Nonempty I] (J : Slot N I) (R : Colour G N) (g : G) :
    (hold J R).trace g = R.trace g := by
  have n0 : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have m0 : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e := congrArg Complex.re (slot_trace J (R.ρ g))
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at e
  rw [Colour.trace,Colour.trace,div_eq_div_iff m0 n0,hold_apply]
  linarith only [e]

end

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] {R : Colour G N} {U : Colour G I}
  {ν : Measure G} [IsProbabilityMeasure ν] {β : ℝ} {P : Measure (Cell → G)}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure ν] in
/-- **A limit depends on the representation only through its normalized trace.** -/
theorem _root_.Theory.WilsonVacuum.Limit.recolour (h : Limit R ν β P)
    (e : ∀ g, U.trace g = R.trace g) : Limit U ν β P := by
  have t : U.trace = R.trace := funext e
  have k (n : ℕ) : torus U ν β n = torus R ν β n := by
    simp only [torus,law,Sides.density,t]
  refine ⟨h.prob,?_⟩
  simp only [k]
  exact h.tends

end

/-! ## Repeated links -/

section
variable {ι X : Type} [Fintype ι] [DecidableEq X]

/-- All fibres of g have n elements. -/
def Evenly (n : ℕ) (g : ι → X) : Prop := ∀ i, (Finset.univ.filter fun k => g k = g i).card = n

theorem Evenly.sum {n : ℕ} {g : ι → X} (h : Evenly n g) (f : X → ℝ) :
    ∑ i, f (g i) = n * ∑ x ∈ Finset.univ.image g, f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image g) (g := g)
    (fun i hi => Finset.mem_image_of_mem g hi),Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.sum_congr rfl fun k hk => congrArg f (Finset.mem_filter.mp hk).2,Finset.sum_const,h i,
    nsmul_eq_mul]

/-- Every link gets the copies 0, …, n-1. -/
theorem even_copies {κ : Type} [Fintype κ] {g : κ → X} (gi : Function.Injective g) (n : ℕ) :
    Evenly n fun p : κ × Fin n => g p.1 := by
  classical
  intro i
  have e : (Finset.univ.filter fun k : κ × Fin n => g k.1 = g i.1) =
      {i.1} ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_singleton,
      and_true,gi.eq_iff]
  rw [e,Finset.card_product,Finset.card_singleton,Finset.card_univ,Fintype.card_fin,one_mul]

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [DecidableEq ι] in
theorem agree_even {g : ι → Cell} {n : ℕ} (hn : 0 < n) (gi : Evenly n g) (β : ℝ) (a b : Cell → G) :
    Real.exp (β * agree R (Finset.univ.image g) a b) =
      Real.exp (β * (1 + 2 * (Finset.univ.image g).card)) *
        Real.exp (-(β / (Fintype.card N * n) / 2) *
          ‖(WithLp.toLp 2 (look R g a) : PiLp 2 fun _ : ι => Matrix N N ℂ) -
            WithLp.toLp 2 (look R g b)‖^2) := by
  have n0 : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have n1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.exp_add,agree,PiLp.norm_sq_eq_of_L2]
  congr 1
  have e (c : Cell) : R.trace (a c * (b c)⁻¹) =
      1 - ‖R.ρ (a c) - R.ρ (b c)‖^2 / (2 * Fintype.card N) := by
    rw [← cost_norm]
    ring
  have s := gi.sum fun c => ‖R.ρ (a c) - R.ρ (b c)‖^2
  simp only [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  change _ = _ + -(β / (Fintype.card N * n) / 2) * ∑ i, ‖R.ρ (a (g i)) - R.ρ (b (g i))‖^2
  rw [s]
  field_simp
  ring

/-- **The exact one-step inequality with n copies of the noise.** -/
theorem _root_.Theory.WilsonVacuum.Limit.copy_step (h : Limit R ν β P) (hb : 0 < β)
    {g : ι → Cell} {n : ℕ} (hn : 0 < n) (gi : Evenly n g) (hg : ∀ i, (g i).1 0 = 1 ∧ (g i).2 ≠ 0)
    {Ψ : (ι → Matrix N N ℂ) → F} (m : Mild Ψ) (l : Lines Ψ) :
    2 * ∫ z, ‖Ψ (look R g z)‖^2 ∂P.map axial ≤
      ∫ z, echo (β / (Fintype.card N * n)) Ψ (look R g z) (look R g (fold z)) ∂P.map axial +
        ∫ z, ⟪Ψ (look R g z),Ψ (look R g (fold z))⟫_ℝ ∂P.map axial := by
  classical
  have := h.prob
  have := h.axial_prob
  have n0 : 0 < (Fintype.card N : ℝ) * n :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hn)
  have b0 : 0 < β / (Fintype.card N * n) := div_pos hb n0
  let b := β / (Fintype.card N * n)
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
    filter_upwards [hf (eventually_ge_atTop (D.sup size))] with q0 hq
    obtain ⟨c,w,K,hc,cw,pw,sK,k⟩ := cut_form (L := 2*q0+1+1) (H := q0+1) R ν (by omega) (by omega)
      hb.le (E := D) hD (wrap_injOn hq)
    refine le_of_le_of_eq ?_
      (k D q (fun e he => ⟨(hD e he).2,(hD e he).1.ge,fits hq he⟩) rq cq).symm
    refine mul_nonneg hc.le ?_
    let μ := Measure.pi fun _ : Link (2*q0+1+1) => ν
    let Φ (x : Link (2*q0+1+1) → G) : PiLp 2 fun _ : ι => Matrix N N ℂ :=
      WithLp.toLp 2 (look R g (axial (unroll (2*q0+1+1) x)))
    have co := unroll_cont (G := G) (2*q0+1+1)
    have cΦ : Continuous Φ := (PiLp.continuous_toLp 2 _).comp (cu.comp (ca.comp co))
    obtain ⟨C,a,hC,ha,tm⟩ := mild_tame m
    have c' : Continuous fun U : PiLp 2 fun _ : ι => Matrix N N ℂ => Ψ (WithLp.ofLp U) :=
      cΨ.comp (PiLp.continuous_ofLp 2 _)
    have s := step μ b0 cw sK cΦ c' tm hC ha (l.harmonic b0 m)
    have m0 : 0 < mass (PiLp 2 fun _ : ι => Matrix N N ℂ) b := mass_pos b0
    have cW := weight_cont b cw sK cΦ
    have cp : Continuous fun p : (Link (2*q0+1+1) → G) × (Link (2*q0+1+1) → G) =>
        ((axial (unroll (2*q0+1+1) p.1),axial (unroll (2*q0+1+1) p.2)) : (Cell → G) × (Cell → G)) :=
      (ca.comp (co.comp continuous_fst)).prodMk (ca.comp (co.comp continuous_snd))
    have e (p : (Link (2*q0+1+1) → G) × (Link (2*q0+1+1) → G)) : w p.1 * w p.2 *
        (q (axial (unroll _ p.1)) (axial (unroll _ p.2)) *
          (Real.exp (β * agree R D (axial (unroll _ p.1)) (axial (unroll _ p.2))) *
            Real.exp (K p.1 p.2))) = Real.exp (β * (1 + 2 * D.card)) *
              (weight b w K Φ p * q (axial (unroll _ p.1)) (axial (unroll _ p.2))) := by
      rw [agree_even hn gi]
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
      · have e : (fun p : (Link (2*q0+1+1) → G) × (Link (2*q0+1+1) → G) =>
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

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  {V : (κ → Matrix N N ℂ) → Matrix I I ℂ} {g : κ → Cell} {r : ℕ}

omit [DecidableEq κ] in
/-- Translated blocks repeat every link as often as one block. -/
theorem spots_even {n : ℕ} (gi : Evenly n g) (hg : ∀ e, 0 ≤ (g e).1 1 ∧ (g e).1 1 < r) (M : ℕ) :
    Evenly n (spots g r M) := by
  classical
  rintro ⟨j,e⟩
  have s : (Finset.univ.filter fun p : Fin M × κ => spots g r M p = spots g r M (j,e)) =
      {j} ×ˢ Finset.univ.filter fun f => g f = g e := by
    ext ⟨k,f⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
    constructor
    · intro h
      have a : (g f).1 1 + (k * r : ℕ) = (g e).1 1 + (j * r : ℕ) := by
        have := congrArg (fun q : Cell => q.1 1) h
        simpa only [spots,Pi.add_apply,ahead_side] using this
      have be := hg e
      have bf := hg f
      have jk : (k : ℕ) = j := by
        push_cast at a
        rcases lt_trichotomy (k : ℕ) j with q | q | q
        · have : ((k : ℕ) : ℤ) + 1 ≤ j := by exact_mod_cast q
          nlinarith only [this,a,be,bf]
        · exact q
        have : ((j : ℕ) : ℤ) + 1 ≤ k := by exact_mod_cast q
        nlinarith only [this,a,be,bf]
      have jk' : k = j := Fin.ext jk
      subst jk'
      have h' : (((g f).1 + ahead (k * r),(g f).2) : Cell) = ((g e).1 + ahead (k * r),(g e).2) := h
      obtain ⟨s,t⟩ := Prod.mk.inj h'
      exact ⟨rfl,Prod.ext (add_right_cancel s) t⟩
    rintro ⟨rfl,h⟩
    change ((g f).1 + _,(g f).2) = ((g e).1 + _,(g e).2)
    rw [h]
  rw [s,Finset.card_product,Finset.card_singleton,one_mul]
  exact gi e

/-- **The exact one-step inequality for a product of blocks with n copies of the noise.** -/
theorem _root_.Theory.WilsonVacuum.Limit.copy_chain [IsProbabilityMeasure P] (h : Limit R ν β P)
    (hβ : 0 < β) {n : ℕ} (hn : 0 < n)
    (hb : 0 < β / (Fintype.card N * n)) (gi : Evenly n g)
    (hg : ∀ e, (g e).1 0 = 1 ∧ (g e).2 ≠ 0 ∧ 0 ≤ (g e).1 1 ∧ (g e).1 1 < r)
    (hV : Mild fun m => ofMat (V m)) (lV : Lines fun m => ofMat (V m)) (M : ℕ) :
    2 * ∫ z, ‖ofMat (stack (fun z => V (look R g z)) r M z)‖^2 ∂P.map axial ≤
      pr P (Frob I) (unity G I) (((trans (noisy R g hb hV) r)^M) (unity G I)) +
        ∫ z, ⟪ofMat (stack (fun z => V (look R g z)) r M (fold z)),
          ofMat (stack (fun z => V (look R g z)) r M z)⟫_ℝ ∂P.map axial := by
  have k := h.copy_step hβ (g := spots g r M) hn (spots_even gi (fun e => (hg e).2.2) M)
    (fun p => ⟨by
      change (g p.2).1 0 + ahead (p.1 * r) 0 = 1
      rw [ahead_time,add_zero,(hg p.2).1],(hg p.2).2.1⟩) (chain_mild hV M) (chain_lines lV M)
  simp only [chain_stack] at k
  refine k.trans_eq (congrArg₂ _ ?_ ?_)
  · rw [pr_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [echo_smear hb (chain_mild hV M),trans_pow,climb_noisy]
    rfl
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact real_inner_comm _ _

end

end
end Theory.WilsonCopies
