import math.WilsonLimits

/-!
# The vacuum and the mass gap of strongly coupled lattice Yang–Mills theory

For 0 ≤ β ≤ 1/1152 the infinite-volume Wilson state on ℤ⁴ is unique, and it has a
transfer operator T for one step of time (`WilsonLimits`). Here T is shown to have norm
at most 576 β on the orthogonal complement of the vacuum, so at most 1/2. The vacuum is
unique, and the mass gap in units of the inverse lattice spacing is at least log 2 and at
least log(1/β) - log 576. The lattice spacing is fixed. No continuum limit is taken, and
the bound says nothing about larger β.
-/

set_option autoImplicit false

namespace Theory.WilsonVacuum
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open scoped InnerProductSpace ComplexConjugate
noncomputable section

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/1152)
include hb hs

/-! ## Symmetry, positivity and clustering of the state -/

theorem state_reflective : Reflective (state R ν β) := (state_limit hb hs).reflective

theorem reflect_law : MeasurePreserving reflect (state R ν β) (state R ν β) :=
  (state_reflective R ν hb hs).reflected

/-- Reflection positivity in infinite volume, for a real observable of the half space. -/
theorem positive {s : Finset Cell} (up : ∀ e ∈ s, 0 ≤ e.1 0) {F : C(Cell → G,ℝ)}
    (hF : Uses s F) : 0 ≤ ∫ x, F (reflect x) * F x ∂state R ν β :=
  (state_reflective R ν hb hs).positive s F up hF

/-- Exponential clustering in time for complex local observables, for every rate q between
576 β and 1. -/
theorem cluster_complex {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 576*β ≤ q)
    {s t : Finset Cell} {F E : C(Cell → G,ℂ)}
    (hF : ∀ x y, (∀ e ∈ s, x e = y e) → F x = F y)
    (hE : ∀ x y, (∀ e ∈ t, x e = y e) → E x = E y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖∫ x, conj (F x) * E (shift (Pi.single 0 (n:ℤ)) x) ∂state R ν β -
        (∫ x, conj (F x) ∂state R ν β) * ∫ x, E x ∂state R ν β‖ ≤ C * q^n := by
  have p := state_prob R ν hb hs
  let re (f : C(Cell → G,ℂ)) : C(Cell → G,ℝ) := ⟨fun x => (f x).re,by fun_prop⟩
  let im (f : C(Cell → G,ℂ)) : C(Cell → G,ℝ) := ⟨fun x => (f x).im,by fun_prop⟩
  obtain ⟨a,ha,A⟩ := cluster_rate R ν hb hs hq hq1 hr (s := s) (t := t) (F := re F) (f := re E)
    (fun x y h => congrArg Complex.re (hF x y h)) (fun x y h => congrArg Complex.re (hE x y h))
  obtain ⟨b,hb',B⟩ := cluster_rate R ν hb hs hq hq1 hr (s := s) (t := t) (F := im F) (f := im E)
    (fun x y h => congrArg Complex.im (hF x y h)) (fun x y h => congrArg Complex.im (hE x y h))
  obtain ⟨c,hc,C⟩ := cluster_rate R ν hb hs hq hq1 hr (s := s) (t := t) (F := re F) (f := im E)
    (fun x y h => congrArg Complex.re (hF x y h)) (fun x y h => congrArg Complex.im (hE x y h))
  obtain ⟨d,hd,D⟩ := cluster_rate R ν hb hs hq hq1 hr (s := s) (t := t) (F := im F) (f := re E)
    (fun x y h => congrArg Complex.im (hF x y h)) (fun x y h => congrArg Complex.re (hE x y h))
  refine ⟨a+b+c+d,by positivity,fun n => ?_⟩
  have A := abs_le.mp (A n)
  have B := abs_le.mp (B n)
  have C := abs_le.mp (C n)
  have D := abs_le.mp (D n)
  have sc := shift_cont (G := G) (Pi.single 0 (n:ℤ))
  have cr (f : C(Cell → G,ℂ)) : ∫ x, f x ∂state R ν β =
      ⟨∫ x, (f x).re ∂state R ν β,∫ x, (f x).im ∂state R ν β⟩ := by
    have i := cont_int (P := state R ν β) f.continuous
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
    (b := (a+b) * q^n)).mpr
    ⟨by linarith only [A.1,B.1],by linarith only [A.2,B.2]⟩
  have v := (abs_le (a := (∫ x, (F x).re * (E (shift (Pi.single 0 (n:ℤ)) x)).im ∂state R ν β) +
      -(∫ x, (F x).im * (E (shift (Pi.single 0 (n:ℤ)) x)).re ∂state R ν β) -
      ((∫ x, (F x).re ∂state R ν β) * (∫ x, (E x).im ∂state R ν β) +
        -(∫ x, (F x).im ∂state R ν β) * ∫ x, (E x).re ∂state R ν β))
    (b := (c+d) * q^n)).mpr
    ⟨by linarith only [C.1,D.2],by linarith only [C.2,D.1]⟩
  linarith only [u,v]

/-! ## The mass gap -/

/-- Connected correlations of one observable with its later copies. -/
theorem later_decay {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 576*β ≤ q) (F : Half G) :
    ∃ C : ℝ, ∀ n : ℕ, ‖connected (state R ν β) F n‖ ≤ C * q^n := by
  classical
  obtain ⟨s,_,h⟩ := F.2
  obtain ⟨C,_,k⟩ := cluster_complex R ν hb hs hq hq1 hr (s := s.image flip) (t := s)
    (F := F.1.comp ⟨reflect,reflect_cont⟩) (E := F.1) (fun x y u => h _ _ fun e he => by
      have w := u _ (Finset.mem_image_of_mem flip he)
      change (if e.2 = 0 then _ else _) = if e.2 = 0 then _ else _
      rw [w]) h
  exact ⟨C,k⟩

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
theorem excited [Nontrivial G] : ∃ F : Half G, ∫ x, F.1 x ∂state R ν β = 0 ∧
    0 < (∫ x, conj (F.1 (reflect x)) * F.1 x ∂state R ν β).re := by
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
    exact ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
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
    rw [ite_eq_right one_ne_zero,fe]
  have ri {f : (Cell → G) → ℝ} (h : Continuous f) : Integrable f (state R ν β) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨F,?_,?_⟩
  · change ∫ x, ((φ (x e) - c : ℝ) : ℂ) ∂state R ν β = 0
    rw [integral_complex_ofReal,integral_sub (ri (by fun_prop)) (integrable_const c)]
    simp [c]
  have k : ∫ x, conj (F.1 (reflect x)) * F.1 x ∂state R ν β =
      ((∫ x, ψ (x e) ∂state R ν β : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj ((φ (reflect x e) - c : ℝ) : ℂ) * ((φ (x e) - c : ℝ) : ℂ) = _
    rw [re,Complex.conj_ofReal,← Complex.ofReal_mul,← sq]
    rfl
  rw [k,Complex.ofReal_re]
  exact (mul_pos (by norm_num) pos).trans_le (link_mean R ν hb hs e ψ fun g => sq_nonneg _)

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : Half G →ₗ[ℂ] H} {T : H →L[ℂ] H}

/-- Away from the vacuum every transfer operator of the strongly coupled state has norm
at most 576 β. -/
theorem Realizes.strong_rate (r : Realizes (state R ν β) vec T) (ψ : H)
    (o : ⟪vec one,ψ⟫_ℂ = 0) : ‖T ψ‖ ≤ 576*β * ‖ψ‖ := by
  have h {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr : 576*β ≤ q) : ‖T ψ‖ ≤ q * ‖ψ‖ :=
    (r.gap_iff hq.le).mpr (later_decay R ν hb hs hq hq1 hr) ψ o
  rcases hb.eq_or_lt with z|p
  · subst z
    have t : Tendsto (fun q : ℝ => q * ‖ψ‖) (𝓝[>] 0) (𝓝 (0 * ‖ψ‖)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero]
    refine ge_of_tendsto t ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with q hq
    exact h hq.1 hq.2 (by simpa using hq.1.le)
  exact h (by positivity) (by linarith only [hs]) le_rfl

theorem Realizes.strong (r : Realizes (state R ν β) vec T) :
    ∀ ψ, ⟪vec one,ψ⟫_ℂ = 0 → ‖T ψ‖ ≤ 1/2 * ‖ψ‖ := fun ψ o =>
  (r.strong_rate R ν hb hs ψ o).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hs]) (norm_nonneg _))

end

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
  obtain ⟨H,_,_,_,vec,T,r⟩ := (state_reflective R ν hb hs).realize
  refine ⟨H,_,_,_,vec,T,r.dense,r.pairing,r.step,r.self,r.norm,r.unit,r.fixed,
    r.strong R ν hb hs,r.spectrum_gap (by norm_num)
      (later_decay R ν hb hs (by norm_num) (by norm_num) (by linarith only [hs])),fun _ => ?_⟩
  obtain ⟨F,o,a⟩ := excited R ν hb hs
  refine ⟨vec F,fun z => ?_,?_⟩
  · rw [← r.pairing,z,inner_zero_left,Complex.zero_re] at a
    exact a.false
  rw [r.pairing,← o]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [one])

end
end
end Theory.WilsonVacuum
