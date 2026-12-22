import math.WilsonTent
import math.WilsonVariance
import math.WilsonStrongCoupling

/-!
# The mass gap of lattice Yang–Mills theory closes as β → ∞

Let G be a compact group with a unitary representation ρ, and let some one-parameter subgroup have
a nonzero velocity in ρ. This holds for SU(n) with n ≥ 2 (`special_flow`). For every q < 1 there
are a gauge invariant observable O of finitely many spatial links at time 0 and a number β₀, such
that for all β ≥ β₀ and in every infinite-volume limit of the periodic lattices ℤ⁴

  Cov(O, O one step later) ≥ q Var(O) > 0      (`slow`).

So the norm of the transfer operator on the gauge invariant states orthogonal to the vacuum tends
to one, and the lattice mass tends to zero, along every axis (`RealizesAlong.critical`,
`special_critical`). In other words, the correlation length diverges as β → ∞. A continuum limit
needs this. The theorem does not say that the mass is positive at large β, and it gives no
continuum limit.

The proof compares two bounds for O, the maximum over a conjugation orbit of a weighted sum of
plaquettes. The change of O in one time step is small, by Gaussian domination for currents. The
variance of O has a lower bound, by moves along the one-parameter subgroup.
-/

set_option autoImplicit false

namespace Theory.WilsonCritical
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCurrent Theory.WilsonComb
open Theory.WilsonRough Theory.WilsonProbe Theory.WilsonFlow Theory.WilsonVariance
open scoped Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Matrix
noncomputable section

/-! ## The observable -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N}

/-- The hull of a multiple of M is the multiple of the hull. -/
theorem hull_smul (X M : Matrix N N ℂ) {κ : ℝ} (h : 0 ≤ κ) :
    hull R X (κ • M) = κ * hull R X M := by
  simp only [hull,inner_smul_right]
  exact (Real.mul_iSup_of_nonneg h _).symm

theorem probe_smul (ψ : (Axis → ℤ) → ℝ) (W : Finset (Axis → ℤ)) (X : Matrix N N ℂ) {κ : ℝ}
    (h : 0 ≤ κ) (x : Cell → G) : probe R ψ W X κ x = κ * probe R ψ W X 1 x := by
  rw [probe,hull_smul X _ h,probe,one_smul]

variable [IsTopologicalGroup G]

/-- The observable depends only on finitely many spatial links at time 0. -/
theorem probe_uses {ψ : (Axis → ℤ) → ℝ} {W : Finset (Axis → ℤ)} (hW : ∀ v ∈ W, v 0 = 0)
    (X : Matrix N N ℂ) (κ : ℝ) : ∃ s : Finset Cell, (∀ e ∈ s, Base e) ∧
      ∀ x y : Cell → G, (∀ e ∈ s, x e = y e) → probe R ψ W X κ x = probe R ψ W X κ y := by
  classical
  have one (e : Cell) (h : Base e) : ∃ s : Finset Cell, (∀ i ∈ s, Base i) ∧
      ∀ x y : Cell → G, (∀ i ∈ s, x i = y i) → fix x e = fix y e := (fix_base (R := R) h).uses
  choose! s hs k using one
  refine ⟨W.biUnion fun v => Finset.univ.biUnion fun j : Fin 4 => s (edge (v,plane12) j),
    fun e he => ?_,fun x y q => ?_⟩
  · obtain ⟨v,hv,h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp h
    exact hs _ (base_edge (hW v hv) j) e h
  have f : field R ψ W x = field R ψ W y := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have t (j : Fin 4) : fix x (edge (v,plane12) j) = fix y (edge (v,plane12) j) :=
      k _ (base_edge (hW v hv) j) x y fun i hi => q i (Finset.mem_biUnion.mpr
        ⟨v,hv,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩⟩)
    rw [face_edge,face_edge,t 0,t 1,t 2,t 3]
  rw [probe,probe,f]

end

/-! ## Two bounds together -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N}

variable [Nonempty N]

/-- **A slow observable at large β.** For every q < 1 there is one gauge invariant observable O of
finitely many spatial links at time 0 whose correlation with its copy one time step later is more
than q times its variance, for all large β and in every infinite-volume limit. -/
theorem slow (Γ : Flow R) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {q : ℝ}
    (hq : q < 1) :
    ∃ O : C(Cell → G,ℝ), (∃ s : Finset Cell, (∀ e ∈ s, Base e) ∧
        ∀ x y, (∀ e ∈ s, x e = y e) → O x = O y) ∧ GaugeInvariant O ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → G)), β₀ ≤ β → Limit R ν β P →
        0 < ∫ x, (O x - ∫ y, O y ∂P)^2 ∂P ∧
        q * ∫ x, (O x - ∫ y, O y ∂P)^2 ∂P <
          ∫ x, (O x - ∫ y, O y ∂P) * (O (shift (unit 0) x) - ∫ y, O y ∂P) ∂P := by
  obtain ⟨net,hJ⟩ := finite_net R Γ.X Γ.ne
  set L := ‖Γ.X‖ with hL
  have L0 : 0 < L := Γ.speed
  set d : ℝ := (Module.finrank ℝ (Matrix N N ℂ) : ℝ) with hd
  -- the lower bound for the variance
  set K := net.card * √(2 * Real.exp (L^2 * 4)) + 1 with hK
  have K0 : 0 < K := by positivity
  set c := (L^2 / 4 / K)^2 with hc
  have c0 : 0 < c := by positivity
  have p0 : 0 < 1 - q := sub_pos.mpr hq
  -- the length in time
  obtain ⟨T,hT⟩ := exists_nat_gt (L^2 * d / ((1-q) * c))
  have T0 : (0:ℝ) < T := lt_of_le_of_lt (by positivity) hT
  have hT' : L^2 * d < (1-q) * c * T := by
    have := (div_lt_iff₀ (mul_pos p0 c0)).mp hT
    linarith only [this]
  obtain ⟨W,ψ,E,φ,S,a,B,hW,hE,hφ,parts,hS,ha,hB,pos,ratio,cost⟩ :=
    WilsonTent.data T (Nat.cast_pos.mp T0)
  obtain ⟨C,hC,energy⟩ := probe_energy R ν hW hE hφ (parts (Matrix N N ℂ)) Γ.X
  obtain ⟨δ,hδ,spread⟩ := variance Γ ν hS ha hB pos hJ
  set P2 := ∑ v ∈ W, ψ v * curl a (v,plane12) with hP2
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- the size of β
  set u := (L * P2⁻¹)^2 * C with hu
  have u0 : 0 ≤ u := by positivity
  set s₀ := min δ ((1-q) * c / (u+1)) with hs₀
  have s00 : 0 < s₀ := lt_min hδ (by positivity)
  refine ⟨⟨probe R ψ W Γ.X 1,probe_cont R ψ W Γ.X 1⟩,probe_uses hW Γ.X 1,
    fun h x => probe_regauge R ψ W Γ.X 1 h x,Fintype.card N / s₀^2,by positivity,
    fun β P hβ h => ?_⟩
  have := h.prob
  have b1 : 1 / s₀^2 ≤ β / Fintype.card N := by
    rw [div_le_div_iff₀ (by positivity) n0,one_mul]
    exact (div_le_iff₀ (by positivity)).mp hβ
  have b0 : 0 < β / Fintype.card N := lt_of_lt_of_le (by positivity) b1
  have hb : 0 < β := by
    have := mul_pos b0 n0
    rwa [div_mul_cancel₀ _ n0.ne'] at this
  set b := β / Fintype.card N with hbd
  have r0 : 0 < √b := Real.sqrt_pos.mpr b0
  set s := 1 / √b with hsd
  have sp : 0 < s := by positivity
  have sb : s * √b = 1 := by
    rw [hsd]
    field_simp
  have ss : s ≤ s₀ := by
    have k : 1 / s₀ ≤ √b := by
      refine Real.le_sqrt_of_sq_le ?_
      rwa [div_pow,one_pow]
    rw [hsd,div_le_iff₀ r0]
    exact (div_le_iff₀' s00).mp k
  set κ := √b * P2⁻¹ with hκ
  have κ0 : 0 < κ := by positivity
  set O := probe R ψ W Γ.X 1 with hO
  set A := probe R ψ W Γ.X κ with hA
  have cO : Continuous O := probe_cont R ψ W Γ.X 1
  have cA : Continuous A := probe_cont R ψ W Γ.X κ
  have cs := shift_cont (G := G) (unit 0)
  have AO (x : Cell → G) : A x = κ * O x := probe_smul ψ W Γ.X κ0.le x
  change 0 < ∫ x, (O x - ∫ y, O y ∂P)^2 ∂P ∧ q * ∫ x, (O x - ∫ y, O y ∂P)^2 ∂P <
    ∫ x, (O x - ∫ y, O y ∂P) * (O (shift (unit 0) x) - ∫ y, O y ∂P) ∂P
  set m := ∫ y, O y ∂P with hm
  set V := ∫ x, (O x - m)^2 ∂P with hV
  set Z := ∫ x, (O x - m) * (O (shift (unit 0) x) - m) ∂P with hZ
  -- the variance
  have v1 := spread β P s (κ * m) hb sp (ss.trans (min_le_left _ _)) sb h
  have v2 : ∫ x, (A x - κ * m)^2 ∂P = κ^2 * V := by
    have r (x : Cell → G) : (A x - κ * m)^2 = κ^2 * (O x - m)^2 := by
      rw [AO]
      ring
    simp only [r]
    exact integral_const_mul _ _
  rw [v2] at v1
  have v3 : L^2 / 4 ≤ K * √(κ^2 * V) := by
    refine v1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : √(2 * Real.exp (L^2 * ∑ p ∈ B, curl a p^2)) ≤ √(2 * Real.exp (L^2 * 4)) := by
      gcongr
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) net.card)
    linarith only [this]
  have V0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have v4 : c ≤ κ^2 * V := by
    have k : L^2 / 4 / K ≤ √(κ^2 * V) := (div_le_iff₀' K0).mpr v3
    have := pow_le_pow_left₀ (by positivity) k 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have Vp : 0 < V := by
    by_contra k
    have z : V = 0 := le_antisymm (not_lt.mp k) V0
    rw [z,mul_zero] at v4
    linarith only [v4,c0]
  -- the change in one step
  have e1 := energy β P P2⁻¹ hb h
  have e2 : ∫ x, (A (shift (unit 0) x) - A x)^2 ∂P = κ^2 * (2 * V - 2 * Z) := by
    have i1 : Integrable (fun x => (O (shift (unit 0) x) - m)^2) P := cont_int (by fun_prop)
    have i2 : Integrable (fun x => (O x - m)^2) P := cont_int (by fun_prop)
    have i3 : Integrable (fun x => 2 * ((O x - m) * (O (shift (unit 0) x) - m))) P :=
      cont_int (by fun_prop)
    have t : ∫ x, (O (shift (unit 0) x) - m)^2 ∂P = V := by
      have k := integral_map (μ := P) (h.translate (unit 0)).measurable.aemeasurable
        (f := fun x => (O x - m)^2) (by fun_prop)
      rw [(h.translate (unit 0)).map_eq] at k
      exact k.symm
    have r (x : Cell → G) : (A (shift (unit 0) x) - A x)^2 = κ^2 *
        ((O (shift (unit 0) x) - m)^2 + (O x - m)^2 -
          2 * ((O x - m) * (O (shift (unit 0) x) - m))) := by
      rw [AO,AO]
      ring
    have j : Integrable (fun x => (O (shift (unit 0) x) - m)^2 + (O x - m)^2) P := i1.add i2
    simp only [r]
    rw [integral_const_mul,integral_sub j i3,integral_add i1 i2,integral_const_mul,t]
    ring
  rw [e2] at e1
  have e3 : (L * P2⁻¹)^2 * (d * ∑ e ∈ E, φ e^2 + C / √b) < 2 * ((1-q) * c) := by
    have f1 : (L * P2⁻¹)^2 * (d * ∑ e ∈ E, φ e^2) < (1-q) * c := by
      have g : (P2⁻¹)^2 * ∑ e ∈ E, φ e^2 ≤ 1 / T := by
        rw [inv_pow,inv_mul_le_iff₀ (pow_pos pos 2),mul_one_div,le_div_iff₀ T0]
        linarith only [ratio]
      calc (L * P2⁻¹)^2 * (d * ∑ e ∈ E, φ e^2) = L^2 * d * ((P2⁻¹)^2 * ∑ e ∈ E, φ e^2) := by ring
        _ ≤ L^2 * d * (1 / T) := mul_le_mul_of_nonneg_left g (by positivity)
        _ = L^2 * d / T := by ring
        _ < (1-q) * c := (div_lt_iff₀ T0).mpr hT'
    have f2 : (L * P2⁻¹)^2 * (C / √b) ≤ (1-q) * c := by
      have g : s * (u+1) ≤ (1-q) * c :=
        (le_div_iff₀ (by positivity)).mp (ss.trans (min_le_right _ _))
      have : (L * P2⁻¹)^2 * (C / √b) = u * s := by
        rw [hu,hsd]
        ring
      rw [this]
      linarith only [g,sp]
    rw [mul_add]
    linarith only [f1,f2]
  refine ⟨Vp,?_⟩
  have k1 : κ^2 * (V - Z) < κ^2 * ((1-q) * V) := by
    have := mul_le_mul_of_nonneg_left v4 p0.le
    linarith only [e1,e3,this]
  have k2 := lt_of_mul_lt_mul_left k1 (by positivity)
  linarith only [k2]

end

/-! ## The transfer operator -/

section
variable {G : Type} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- The reversal of time does not move the spatial links at time 0. -/
theorem reflect_base {e : Cell} (h : Base e) (x : Cell → G) : reflect x e = x e := by
  have f : WilsonVacuum.flip e = e := by
    refine Prod.ext (funext fun k => ?_) rfl
    by_cases z : k = 0
    · subst z
      simp [WilsonVacuum.flip,h.1,h.2]
    simp [WilsonVacuum.flip,z]
  change (if e.2 = 0 then _ else _) = _
  rw [if_neg h.2,f]

/-- A real observable of the spatial links at time 0, minus a constant, as an observable of the
half space. -/
def lower (O : C(Cell → G,ℝ)) (h : ∃ s : Finset Cell, (∀ e ∈ s, Base e) ∧
    ∀ x y, (∀ e ∈ s, x e = y e) → O x = O y) (m : ℝ) : Half G :=
  ⟨⟨fun x => ((O x - m : ℝ) : ℂ),by fun_prop⟩,by
    obtain ⟨s,hs,k⟩ := h
    exact ⟨s,fun e he => (hs e he).1.ge,fun x y q => by
      simp only [ContinuousMap.coe_mk,k x y q]⟩⟩

variable [MeasurableSpace G] {P : Measure (Cell → G)} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

theorem lower_pair (r : Realizes P vec T) (O : C(Cell → G,ℝ)) (h : ∃ s : Finset Cell,
    (∀ e ∈ s, Base e) ∧ ∀ x y, (∀ e ∈ s, x e = y e) → O x = O y) (m : ℝ) (E : Half G) :
    ⟪vec (lower O h m),vec E⟫_ℂ = ∫ x, ((O x - m : ℝ) : ℂ) * E.1 x ∂P := by
  rw [r.pairing]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have k : O (reflect x) = O x := by
    obtain ⟨s,hs,k⟩ := h
    exact k _ _ fun e he => reflect_base (hs e he) x
  change conj ((O (reflect x) - m : ℝ) : ℂ) * E.1 x = _
  rw [k,Complex.conj_ofReal]

end

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N}

/-- One time step loses less than the factor q on the state of the slow observable. -/
theorem slow_state (Γ : Flow R) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {q : ℝ}
    (hq : q < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → G)), β₀ ≤ β →
      Limit R ν β P → ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}, Realizes P vec T →
          ∃ F : Half G, GaugeInvariant F.1 ∧ ⟪vec one,vec F⟫_ℂ = 0 ∧
            q * ‖vec F‖ < ‖T (vec F)‖ := by
  obtain ⟨O,hO,inv,β₀,h0,main⟩ := slow Γ ν hq
  refine ⟨β₀,h0,fun β P hβ h H _ _ _ vec T r => ?_⟩
  have := h.prob
  obtain ⟨Vp,k⟩ := main β P hβ h
  set m := ∫ y, O y ∂P with hm
  set V := ∫ x, (O x - m)^2 ∂P
  set Z := ∫ x, (O x - m) * (O (shift (unit 0) x) - m) ∂P
  let F := lower O hO m
  have norm : ‖vec F‖^2 = V := by
    have a := lower_pair r O hO m F
    have b : ∫ x, ((O x - m : ℝ) : ℂ) * F.1 x ∂P = ((V : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change ((O x - m : ℝ) : ℂ) * ((O x - m : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul,← sq]
    have c : ⟪vec F,vec F⟫_ℂ = ((V : ℝ) : ℂ) := a.trans b
    have e := inner_self_eq_norm_sq (𝕜 := ℂ) (vec F)
    rw [c,RCLike.re_to_complex,Complex.ofReal_re] at e
    exact e.symm
  have step : ⟪vec F,T (vec F)⟫_ℂ = ((Z : ℝ) : ℂ) := by
    rw [r.step,lower_pair r O hO m,← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ((O x - m : ℝ) : ℂ) * ((O (shift (unit 0) x) - m : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
  refine ⟨F,fun g x => ?_,?_,?_⟩
  · change ((O (regauge g x) - m : ℝ) : ℂ) = ((O x - m : ℝ) : ℂ)
    rw [inv g x]
  · rw [r.pairing]
    have e : ∫ x, conj ((one : Half G).1 (reflect x)) * F.1 x ∂P =
        ((∫ x, (O x - m) ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change conj (1:ℂ) * ((O x - m : ℝ) : ℂ) = _
      rw [map_one,one_mul]
    rw [e,integral_sub (cont_int O.continuous) (integrable_const m),integral_const,
      probReal_univ,one_smul,← hm,sub_self,Complex.ofReal_zero]
  have c := norm_inner_le_norm (𝕜 := ℂ) (vec F) (T (vec F))
  rw [step,Complex.norm_real] at c
  have c' := (le_abs_self Z).trans c
  rw [← norm] at k Vp
  have p : 0 < ‖vec F‖ := by
    by_contra n
    have z : ‖vec F‖ = 0 := le_antisymm (not_lt.mp n) (norm_nonneg _)
    rw [z] at Vp
    norm_num at Vp
  refine lt_of_mul_lt_mul_left ?_ p.le
  calc ‖vec F‖ * (q * ‖vec F‖) = q * ‖vec F‖^2 := by ring
    _ < _ := k.trans_le c'

/-- **The lattice mass tends to zero as β → ∞.** For every m > 0 there is β₀ such that for all
β ≥ β₀, in every infinite-volume limit and along every axis, some gauge invariant local observable
of mean zero loses less than the factor e^(-m) in one step. -/
theorem critical (Γ : Flow R) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {m : ℝ}
    (hm : 0 < m) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → G)), β₀ ≤ β →
      Limit R ν β P → ∀ (a : Axis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H},
          RealizesAlong a P vec T → ∃ F, GaugeInvariant F.1 ∧
            ⟪vec (oneAlong a),vec F⟫_ℂ = 0 ∧ Real.exp (-m) * ‖vec F‖ < ‖T (vec F)‖ := by
  obtain ⟨β₀,h0,k⟩ := slow_state Γ ν (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm))
  refine ⟨β₀,h0,fun β P hβ h a H _ _ _ vec T r => ?_⟩
  obtain ⟨F,i,o,z⟩ := k β P hβ h (r.here h)
  exact ⟨across a F,across_regauge a i,o,z⟩

/-- Every lower bound for the lattice mass which holds for some β ≥ β₀ is less than m. It is
enough that the bound holds for the states of gauge invariant local observables. -/
theorem mass_vanishes (Γ : Flow R) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → G)), β₀ ≤ β →
      Limit R ν β P → ∀ (a : Axis) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H},
          RealizesAlong a P vec T → ∀ m : ℝ, (∀ F, GaugeInvariant F.1 →
            ⟪vec (oneAlong a),vec F⟫_ℂ = 0 → ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) → m < ε := by
  obtain ⟨β₀,h0,k⟩ := critical Γ ν hε
  refine ⟨β₀,h0,fun β P hβ h a H _ _ _ vec T r m g => ?_⟩
  obtain ⟨F,i,o,z⟩ := k β P hβ h a r
  by_contra n
  have e : Real.exp (-m) ≤ Real.exp (-ε) :=
    Real.exp_le_exp.mpr (neg_le_neg (not_lt.mp n))
  exact absurd (z.trans_le ((g F i o).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))))
    (lt_irrefl _)

end

/-! ## SU(n) -/

section
open Theory.SpecialColour Theory.WilsonStrongCoupling Matrix
variable {n : ℕ}

/-- The velocities 1, -1, 0, …, 0. -/
def speeds (n : ℕ) (k : Fin n) : ℝ := if k.val = 0 then 1 else if k.val = 1 then -1 else 0

theorem speeds_sum (h : 2 ≤ n) : ∑ k, speeds n k = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [speeds]

/-- The diagonal matrix with entries exp(it), exp(-it), 1, …, 1. -/
def turnAt (h : 2 ≤ n) (t : ℝ) : SU n :=
  ⟨diagonal fun k => Complex.exp (((t * speeds n k : ℝ) : ℂ) * Complex.I),by
    refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,?_⟩
    · rw [star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
      congr 1
      funext k
      rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    rw [det_diagonal,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,← Finset.mul_sum,
      speeds_sum h,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]⟩

/-- The second order remainder of the exponential on the imaginary axis. -/
theorem exp_rest (x : ℝ) : ‖Complex.exp ((x:ℂ) * Complex.I) - 1 - (x:ℂ) * Complex.I‖ ≤ 3 * x^2 := by
  have e : ‖(x:ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rcases le_or_gt |x| 1 with h | h
  · have a := Complex.norm_exp_sub_one_sub_id_le (x := (x:ℂ) * Complex.I) (by rwa [e])
    rw [e,sq_abs] at a
    linarith only [a,sq_nonneg x]
  have a := norm_sub_le (Complex.exp ((x:ℂ) * Complex.I) - 1) ((x:ℂ) * Complex.I)
  have b := norm_sub_le (Complex.exp ((x:ℂ) * Complex.I)) 1
  rw [Complex.norm_exp_ofReal_mul_I,norm_one] at b
  rw [e] at a
  have c : 1 ≤ |x|^2 := one_le_pow₀ h.le
  have d : |x| ≤ |x|^2 := by nlinarith only [h]
  rw [sq_abs] at c d
  linarith only [a,b,c,d]

/-- The Frobenius norm of a diagonal matrix is at most the sum of the norms of its entries. -/
theorem diagonal_norm (d : Fin n → ℂ) : ‖(diagonal d : Matrix (Fin n) (Fin n) ℂ)‖ ≤ ∑ k, ‖d k‖ := by
  have e : (diagonal d : Matrix (Fin n) (Fin n) ℂ) = ∑ k, diagonal (Pi.single k (d k)) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h
      simp [Pi.single_apply]
    simp [diagonal_apply_ne _ h]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [frobenius_norm_diagonal,EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- **SU(n) with n ≥ 2 has a one-parameter subgroup with nonzero velocity.** -/
def special_flow (h : 2 ≤ n) : Flow (defining n) where
  path := turnAt h
  add s t := Subtype.ext (by
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring)
  X := diagonal fun k => ((speeds n k : ℝ) : ℂ) * Complex.I
  ne e := by
    have k := congrFun (congrFun e ⟨0,by omega⟩) ⟨0,by omega⟩
    simp [speeds] at k
  bend := ∑ k, 3 * speeds n k^2
  expand t := by
    have e : (defining n).ρ (turnAt h t) - 1 -
        t • (diagonal fun k => ((speeds n k : ℝ) : ℂ) * Complex.I) =
          diagonal fun k => Complex.exp (((t * speeds n k : ℝ) : ℂ) * Complex.I) - 1 -
            ((t * speeds n k : ℝ) : ℂ) * Complex.I := by
      change diagonal _ - 1 - _ = _
      rw [← diagonal_one,diagonal_sub,← diagonal_smul,diagonal_sub]
      congr 1
      funext k
      simp only [Pi.smul_apply,Complex.real_smul]
      push_cast
      ring
    rw [e]
    refine (diagonal_norm _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (exp_rest _).trans_eq ?_
    ring

variable [NeZero n]

/-- **A slow observable for SU(n), n ≥ 2.** For every q < 1 there is one gauge invariant
observable O of finitely many spatial links at time 0 with Cov(O, O one step later) > q Var(O) for
all large β, in every infinite-volume limit of the periodic lattices. -/
theorem special_slow (h : 2 ≤ n) {q : ℝ} (hq : q < 1) :
    ∃ O : C(Cell → SU n,ℝ), (∃ s : Finset Cell, (∀ e ∈ s, Base e) ∧
        ∀ x y, (∀ e ∈ s, x e = y e) → O x = O y) ∧ GaugeInvariant O ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → SU n)), β₀ ≤ β →
        Limit (defining n) (haar n) β P →
          0 < ∫ x, (O x - ∫ y, O y ∂P)^2 ∂P ∧
          q * ∫ x, (O x - ∫ y, O y ∂P)^2 ∂P <
            ∫ x, (O x - ∫ y, O y ∂P) * (O (shift (unit 0) x) - ∫ y, O y ∂P) ∂P :=
  slow (special_flow h) (haar n) hq

/-- **The mass gap of SU(n) lattice Yang–Mills theory closes as β → ∞, for n ≥ 2.** For every
ε > 0 there is β₀ such that for all β ≥ β₀, in every infinite-volume limit of the periodic
lattices ℤ⁴ and along every axis, the lattice mass is less than ε. This holds already for the mass
measured on gauge invariant local observables. -/
theorem special_critical (h : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (β : ℝ) (P : Measure (Cell → SU n)), β₀ ≤ β →
      Limit (defining n) (haar n) β P → ∀ (a : Axis) {H : Type} [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [CompleteSpace H] {vec : HalfAlong (SU n) a →ₗ[ℂ] H}
        {T : H →L[ℂ] H}, RealizesAlong a P vec T → ∀ m : ℝ, (∀ F, GaugeInvariant F.1 →
          ⟪vec (oneAlong a),vec F⟫_ℂ = 0 → ‖T (vec F)‖ ≤ Real.exp (-m) * ‖vec F‖) → m < ε :=
  mass_vanishes (special_flow h) (haar n) hε

end

end
end Theory.WilsonCritical
