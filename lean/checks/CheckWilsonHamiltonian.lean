import math.WilsonStrongCoupling

set_option autoImplicit false
open Filter Topology MeasureTheory Theory Theory.WilsonLocal Theory.WilsonInfinite
  Theory.WilsonVacuum Theory.SpecialColour Theory.WilsonStrongCoupling
open Theory.PositiveHeat (GeneratesOn)
open scoped InnerProductSpace ComplexConjugate

/-! The definitions behind the statements, written out, and tests of the hypotheses. -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : WilsonTransfer.Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)} {a : Axis}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {vec : HalfAlong G a →ₗ[ℂ] H} {T : H →L[ℂ] H}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [CompleteSpace H] in
/-- A state is physical if gauge invariant local observables come arbitrarily close to it. -/
example (vec : HalfAlong G a →ₗ[ℂ] H) (ψ : H) : ψ ∈ physical vec ↔
    ∀ ε > 0, ∃ F, GaugeInvariant F.1 ∧ ‖ψ - vec F‖ < ε := by
  change ψ ∈ closure (((invariant (HalfAlong G a)).map vec : Submodule ℂ H) : Set H) ↔ _
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun ε _ => ⟨?_,?_⟩
  · rintro ⟨_,⟨F,i,rfl⟩,d⟩
    exact ⟨F,i,by rwa [← dist_eq_norm]⟩
  rintro ⟨F,i,d⟩
  exact ⟨_,⟨F,i,rfl⟩,by rwa [dist_eq_norm]⟩

/-- A heat flow is a strongly continuous semigroup of symmetric operators. -/
example {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (F : HeatGenerator.Flow K) :
    (∀ x, F.T 0 x = x) ∧ (∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, F.T (s+t) x = F.T s (F.T t x)) ∧
      (∀ s x y, ⟪F.T s x,y⟫_ℂ = ⟪x,F.T s y⟫_ℂ) ∧ ∀ x, Continuous fun s => F.T s x :=
  ⟨F.zero,F.add,F.symm,F.strong⟩

/-- y = A x for the generator A of a heat flow: the derivative of F(s) x at s = 0 is -y. -/
theorem heat_graph {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (F : HeatGenerator.Flow K) (x y : K) : (x,y) ∈ (HeatGenerator.H F).graph ↔
      HasDerivWithinAt (fun s => F.T s x) (-y) (Set.Ici 0) 0 := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := (LinearPMap.mem_graph_iff _).mp h
    change u.val = x at hu
    change HeatGenerator.H F u = y at e
    subst hu
    exact e ▸ HeatGenerator.derivative F u
  intro h
  exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨x,h.differentiableWithinAt⟩,rfl,
    (congrArg Neg.neg (h.derivWithin HeatGenerator.unique)).trans (neg_neg y)⟩

/-- T = e^(-A) on the physical states: a heat flow on them has the value T at time 1, and A is
minus its derivative at time 0, with the full domain. -/
example (A : physical vec →ₗ.[ℂ] physical vec) : GeneratesOn A T ↔
    ∃ F : HeatGenerator.Flow (physical vec), (∀ ψ : physical vec, (F.T 1 ψ : H) = T ψ) ∧
      ∀ x y : physical vec, (x,y) ∈ A.graph ↔
        HasDerivWithinAt (fun s => F.T s x) (-y) (Set.Ici 0) 0 := by
  constructor
  · rintro ⟨S,e,F,rfl,rfl⟩
    exact ⟨F,e,heat_graph F⟩
  rintro ⟨F,e,g⟩
  refine ⟨F.T 1,e,F,LinearPMap.eq_of_eq_graph (Submodule.ext fun p => ?_),rfl⟩
  exact (heat_graph F p.1 p.2).trans (g p.1 p.2).symm

/-- y = A x for the generator A of a unitary flow: the derivative of U(t) x at t = 0 is -iy.
So U(t) = e^(-itA) solves the Schrödinger equation. -/
example {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (U : Stone.Flow K) (x y : K) :
    (x,y) ∈ (Stone.generator U).graph ↔
      HasDerivAt (fun t => U.U t x) (-(Complex.I • y)) 0 := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := (LinearPMap.mem_graph_iff _).mp h
    change u.val = x at hu
    change Complex.I • deriv (fun t => U.U t u.val) 0 = y at e
    subst hu
    rw [← e,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
    exact u.2.hasDerivAt
  intro h
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨x,h.differentiableAt⟩,rfl,?_⟩
  change Complex.I • deriv (fun t => U.U t x) 0 = y
  rw [h.deriv,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

/-- The Hamiltonian has no other null vectors than the vacuum if there is a gap. -/
example (r : RealizesAlong a P vec T) (h : Limit R ν β P) (hb : 0 < β) (hs : β ≤ 1/1152)
    {A : physical vec →ₗ.[ℂ] physical vec} (g : GeneratesOn A T) {x : physical vec}
    (z : (x,0) ∈ A.graph) (o : ⟪vec (oneAlong a),(x : H)⟫_ℂ = 0) : x = 0 := by
  have b := (r.strong_energy h hb hs g).1 x 0 z o
  rw [inner_zero_right,Complex.zero_re] at b
  have c : 0 < Real.log (1/β) - Real.log 576 := by
    refine sub_pos.mpr (Real.log_lt_log (by norm_num) ?_)
    rw [lt_one_div (by norm_num) hb]
    linarith only [hs]
  by_contra n
  exact absurd b (not_le.mpr (mul_pos c (pow_pos (norm_pos_iff.mpr n) 2)))

/-- **The hypothesis β > 0 cannot be dropped.** At β = 0 one step in time kills a physical state
which is not zero: the character of a plaquette, less its mean. -/
theorem zero_coupling (r : RealizesAlong a P vec T) (h : Limit R ν 0 P) (hr : ∃ g, R.ρ g ≠ 1) :
    ∃ ψ ∈ physical vec, ψ ≠ 0 ∧ T ψ = 0 := by
  let v := vec ∘ₗ (across a).toLinearMap
  have t : Realizes P v T := r.here h
  let c := WilsonPair.centred R ν
  have inv : ∀ u g, c (u * g * u⁻¹) = c g := fun u g => by
    change R.trace _ - _ = R.trace _ - _
    rw [R.invariant]
  -- at β = 0 all weights are one
  have low (f : C(G,ℝ)) (x : Cell → G) :
      WilsonPair.lower R 0 f x = f (WilsonPair.square fun i => x (WilsonPair.bottom i)) := by
    change Real.exp (∑ p ∈ WilsonPair.below, WilsonPair.cost R 0 p x) * _ = _
    simp only [WilsonPair.cost,zero_mul,Finset.sum_const_zero,Real.exp_zero,one_mul]
  have up (f : C(G,ℝ)) (x : Cell → G) :
      WilsonPair.upper R 0 f x = f (WilsonPair.square fun i => x (WilsonPair.top i)) := by
    change Real.exp (∑ p ∈ WilsonPair.above, WilsonPair.cost R 0 p x) * _ = _
    simp only [WilsonPair.cost,zero_mul,Finset.sum_const_zero,Real.exp_zero,one_mul]
  have mass : ∫ y, R.kernel 0 1 y ∂WilsonPair.haar4 ν = 1 := by
    simp [WilsonTransfer.Colour.kernel]
  have mean (f : C(G,ℝ)) :
      ∫ x, WilsonPair.lower R 0 f x * WilsonPair.upper R 0 1 x ∂P = ∫ g, f g ∂ν := by
    have k := h.tube f 1 fun _ _ => rfl
    rw [WilsonPair.tube_one,WilsonPair.tube_left,WilsonPair.square_law,mass,mul_one,mul_one] at k
    have := h.prob
    have e : ∫ x, WilsonPair.lower R 0 1 x * WilsonPair.upper R 0 1 x ∂P = 1 := by simp [low,up]
    rwa [e,mul_one] at k
  have mean' (f : C(G,ℝ)) (hf : ∀ u g, f (u * g * u⁻¹) = f g) :
      ∫ x, WilsonPair.upper R 0 f x ∂P = ∫ g, f g ∂ν := by
    have k := h.tube 1 f hf
    rw [WilsonPair.tube_one,WilsonPair.tube_symm,WilsonPair.tube_left,WilsonPair.square_law,mass,
      mul_one,mul_one] at k
    have := h.prob
    have e : ∫ x, WilsonPair.lower R 0 1 x * WilsonPair.upper R 0 1 x ∂P = 1 := by simp [low,up]
    rw [e,mul_one] at k
    rw [← k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [low]
  let F := next (WilsonPair.upper R 0 c) (upper_after R c)
  have i : GaugeInvariant F.1 := by
    have k := next_regauge (upper_after (β := 0) R c) (upper_regauge R 0 c inv) 0
    rwa [zero_smul,sub_zero] at k
  refine ⟨v F,?_,fun z => ?_,?_⟩
  · rw [← physical_across]
    exact physical_mem v i
  · -- the inner product with the mirror image is the variance
    have e : ⟪v (past (WilsonPair.lower R 0 c) (lower_before R c)),v F⟫_ℂ =
        ((WilsonPair.variance R ν : ℝ) : ℂ) := by
      rw [t.pairing,show WilsonPair.variance R ν = ∫ g, (c*c) g ∂ν from
        integral_congr_ae (Eventually.of_forall fun g => sq _),← mean (c*c),
        ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change conj ((WilsonPair.lower R 0 c (reflect (reflect x)) : ℝ) : ℂ) *
        ((WilsonPair.upper R 0 c (shift (Pi.single 0 (-1)) x) : ℝ) : ℂ) =
          ((WilsonPair.lower R 0 (c*c) x * WilsonPair.upper R 0 1 x : ℝ) : ℂ)
      have s : (fun i => shift (Pi.single 0 (-1)) x (WilsonPair.top i)) =
          fun i => x (WilsonPair.bottom i) := by
        funext i
        simp only [shift,WilsonPair.top,WilsonPair.bottom,unit]
        rw [add_assoc,← Pi.single_add]
        simp
      rw [reflect_reflect,Complex.conj_ofReal,← Complex.ofReal_mul,low,up,low,up,s]
      simp
    rw [z,inner_zero_right] at e
    have k := WilsonPair.variance_ge R ν hr
    have q : WilsonPair.variance R ν = 0 := by exact_mod_cast e.symm
    have n : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [q] at k
    exact absurd k (not_le.mpr (by positivity))
  -- its mean is zero, and at β = 0 the step kills every state of mean zero
  have o : ⟪vec (oneAlong a),v F⟫_ℂ = 0 := by
    have k := t.pair_next h.reflective (upper_after (β := 0) R c)
    have m : ∫ g, c g ∂ν = 0 := by
      change ∫ g, (R.trace g - WilsonPair.centre R ν) ∂ν = 0
      rw [integral_sub (R.cont_trace.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
      simp [WilsonPair.centre]
    rw [mean' c inv,m,Complex.ofReal_zero] at k
    exact k
  have b := r.strong_rate h le_rfl (by norm_num) _ o
  rw [mul_zero,zero_mul] at b
  exact norm_le_zero_iff.mp b

/-- **The representation must be faithful.** For the trivial representation all weights are one,
at every β. If the group has a representation R' which is not trivial, then one step in time
kills a physical state which is not zero. -/
theorem trivial_representation (flat : ∀ g, R.ρ g = 1) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] {R' : WilsonTransfer.Colour G M} (hr : ∃ g, R'.ρ g ≠ 1)
    (r : RealizesAlong a P vec T) (h : Limit R ν β P) : ∃ ψ ∈ physical vec, ψ ≠ 0 ∧ T ψ = 0 := by
  have one (g : G) : R.trace g = 1 := by
    rw [← R.identity]
    unfold WilsonTransfer.Colour.trace
    rw [flat,flat]
  have same (L : ℕ) [NeZero L] : law R ν L β = law R' ν L 0 := by
    have e : (grid (side L)).density R β = (grid (side L)).density R' 0 := by
      funext x
      simp [Sides.density,one]
    unfold law
    rw [e]
  have k : Limit R' ν 0 P := by
    obtain ⟨p,l,nb,hl,t⟩ := h
    exact ⟨p,l,nb,hl,fun f => by simpa only [torus,same] using t f⟩
  exact zero_coupling r k hr

end

/-- The hypotheses can be met at every coupling β > 0. Here SU(3) at β = 6. -/
example : ∃ (P : Measure (Cell → SU 3)) (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (vec : HalfAlong (SU 3) 0 →ₗ[ℂ] H)
    (T : H →L[ℂ] H) (A : physical vec →ₗ.[ℂ] physical vec), Limit (defining 3) (haar 3) 6 P ∧
      RealizesAlong 0 P vec T ∧ GeneratesOn A T ∧ IsSelfAdjoint A := by
  obtain ⟨P,l,H,_,_,_,vec,T,r⟩ := special_transfer (n := 3) 6 0
  obtain ⟨A,g,_⟩ := special_hamiltonian (by norm_num) l r
  exact ⟨P,H,_,_,_,vec,T,A,l,r,g,g.self_adjoint⟩

#print axioms Theory.PositiveHeat.generates_iff
#print axioms Theory.PositiveHeat.Generates.unique
#print axioms Theory.PositiveHeat.Generates.step_unique
#print axioms Theory.PositiveHeat.Generates.mass_iff
#print axioms Theory.PositiveHeat.generates_on
#print axioms Theory.PositiveHeat.GeneratesOn.mass_iff
#print axioms Theory.WilsonMidplane.layer
#print axioms Theory.WilsonVacuum.Limit.layer
#print axioms Theory.WilsonVacuum.Limit.move
#print axioms Theory.WilsonVacuum.Realizes.renewed
#print axioms Theory.WilsonVacuum.Realizes.null
#print axioms Theory.WilsonVacuum.Realizes.kernel
#print axioms Theory.WilsonVacuum.RealizesAlong.kernel
#print axioms Theory.WilsonVacuum.RealizesAlong.ker_eq
#print axioms Theory.WilsonVacuum.RealizesAlong.injective_on
#print axioms Theory.WilsonVacuum.RealizesAlong.strictly
#print axioms Theory.WilsonVacuum.RealizesAlong.never_zero
#print axioms Theory.WilsonVacuum.RealizesAlong.hamiltonian
#print axioms Theory.WilsonVacuum.RealizesAlong.energy
#print axioms Theory.WilsonVacuum.RealizesAlong.clear
#print axioms Theory.WilsonVacuum.RealizesAlong.energy_le
#print axioms Theory.WilsonVacuum.RealizesAlong.strong_energy
#print axioms Theory.WilsonStrongCoupling.special_kernel
#print axioms Theory.WilsonStrongCoupling.special_hamiltonian
#print axioms Theory.WilsonStrongCoupling.special_energy
#print axioms zero_coupling
#print axioms trivial_representation
