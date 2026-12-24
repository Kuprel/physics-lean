import math.WilsonStrict

/-!
# Many separate trials do not all fail

Let f be a continuous function of finitely many spatial links with values in [0,1] which is not
identically 0. Let f_0, f_1, ... be translates of f which use disjoint sets of links. In every
infinite-volume limit P, the mean of ∏_{i<K} (1 - f_i) in the axial gauge tends to 0 as K → ∞
(`Limit.rare`). It is at most c^K, where c < 1 is the same for all such families of
translates (`Limit.rare_rate`).

The proof averages f over its links, one after the other, with the conditional equations
(`Limit.heat_fill`). The result g is positive everywhere, so it is at least some δ > 0 by
compactness. The other factors do not use these links. So each new factor multiplies the mean
by at most 1 - δ. No independence and no mixing property of P are used.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonRail
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-! ## Averages over the links of one factor -/

omit [ν.IsHaarMeasure] in
theorem heat_nonneg (e : Cell) {f : C(Cell → G,ℝ)} (f0 : ∀ x, 0 ≤ f x) (x : Cell → G) :
    0 ≤ heat R β ν e f x := by
  rw [heat_apply]
  exact div_nonneg (integral_nonneg fun g => mul_nonneg (Real.exp_pos _).le (f0 _))
    (heat_mass R β ν e x).le

/-- One factor of a product may be averaged over a spatial link which the other factor F does
not use. The first factor is a translate of f. -/
theorem _root_.Theory.WilsonVacuum.Limit.heat_factor (h : Limit R ν β P) {e : Cell}
    (he : e.2 ≠ 0) {s t : Finset Cell} {f F : C(Cell → G,ℝ)} (u : Uses s f) (w : Uses t F)
    (a : Axis → ℤ) (k : ∀ x g, F (Function.update x (moved a e) g) = F x) :
    ∫ z, F z * f (shift a z) ∂P.map axial =
      ∫ z, F z * heat R β ν e f (shift a z) ∂P.map axial := by
  classical
  have v : Uses (t ∪ s.image (moved a)) (F * f.comp (shiftMap a)) := fun x y l =>
    congrArg₂ (· * ·) (w x y fun i hi => l i (Finset.mem_union_left _ hi))
      (u (shift a x) (shift a y) fun i hi =>
        l _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  have key := h.axial_heat (e := moved a e) he v
  rw [heat_mul R β ν (moved a e) F _ k] at key
  refine key.symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  exact congrArg (F z * ·) (heat_moved R β ν a e f z).symm

/-- **The average over the links in B is positive everywhere.** Suppose that every configuration
can be changed on B so that f becomes positive. Then f can be replaced by a function g > 0 in
all means with a factor F which does not use B. The same g works for all translates. -/
theorem _root_.Theory.WilsonVacuum.Limit.heat_fill (h : Limit R ν β P) {B : Finset Cell}
    (hB : ∀ e ∈ B, e.2 ≠ 0) {s : Finset Cell} {f : C(Cell → G,ℝ)} (u : Uses s f)
    (f0 : ∀ x, 0 ≤ f x) (c : ∀ x : Cell → G, ∃ x', (∀ e ∉ B, x' e = x e) ∧ 0 < f x') :
    ∃ g : C(Cell → G,ℝ), (∀ x, 0 < g x) ∧ ∀ (a : Axis → ℤ) (t : Finset Cell)
      (F : C(Cell → G,ℝ)), Uses t F →
      (∀ e ∈ B, ∀ x y, F (Function.update x (moved a e) y) = F x) →
      ∫ z, F z * f (shift a z) ∂P.map axial = ∫ z, F z * g (shift a z) ∂P.map axial := by
  classical
  induction B using Finset.induction_on generalizing s f with
  | empty =>
    refine ⟨f,fun x => ?_,fun _ _ _ _ _ => rfl⟩
    obtain ⟨x',e,q⟩ := c x
    rwa [show x' = x from funext fun i => e i (by simp)] at q
  | insert e B _ ih =>
    have he := hB e (Finset.mem_insert_self e B)
    obtain ⟨g,g0,hg⟩ := ih (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      (f := heat R β ν e f) (heat_uses u) (heat_nonneg e f0) fun x => by
        obtain ⟨x',k,q⟩ := c x
        refine ⟨Function.update x' e (x e),fun i hi => ?_,heat_open e f0 (g := x' e) ?_⟩
        · by_cases j : i = e
          · subst j; exact Function.update_self _ _ _
          rw [Function.update_of_ne j]
          exact k i (by simp [j,hi])
        rwa [Function.update_idem,Function.update_eq_self]
    refine ⟨g,g0,fun a t F w k => ?_⟩
    rw [h.heat_factor he u w a (k e (Finset.mem_insert_self e B))]
    exact hg a t F w fun i hi => k i (Finset.mem_insert_of_mem hi)

/-! ## Products of many factors -/

/-- **The product of K factors has mean at most c^K**, with the same c < 1 for all translates
which use disjoint sets of links. -/
theorem _root_.Theory.WilsonVacuum.Limit.rare_rate (h : Limit R ν β P) {E : Finset Cell}
    (hE : ∀ e ∈ E, e.2 ≠ 0) {f : C(Cell → G,ℝ)} (u : Uses E f) (f0 : ∀ z, 0 ≤ f z)
    (f1 : ∀ z, f z ≤ 1) {z₀ : Cell → G} (p : 0 < f z₀) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ a : ℕ → Axis → ℤ,
      (∀ i j, i ≠ j → Disjoint (E.image (moved (a i))) (E.image (moved (a j)))) →
      ∀ K : ℕ, ∫ z, ∏ i ∈ Finset.range K, (1 - f (shift (a i) z)) ∂P.map axial ≤ c^K := by
  classical
  have hp := h.prob
  obtain ⟨g,g0,hg⟩ := h.heat_fill hE u f0 fun x =>
    ⟨fun e => if e ∈ E then z₀ e else x e,fun e he => if_neg he,by
      rwa [u _ z₀ fun e he => if_pos he]⟩
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn ⟨z₀,Set.mem_univ _⟩ g.continuous.continuousOn
  have low (z : Cell → G) : min (g y) 1 ≤ g z := (min_le_left _ _).trans (hy (Set.mem_univ z))
  have pos : 0 < min (g y) 1 := lt_min (g0 y) one_pos
  have one : min (g y) 1 ≤ 1 := min_le_right _ _
  generalize min (g y) 1 = δ at low pos one
  refine ⟨1-δ,sub_nonneg.mpr one,sub_lt_self 1 pos,fun a d K => ?_⟩
  let F (K : ℕ) : C(Cell → G,ℝ) := ∏ i ∈ Finset.range K, (1 - f.comp (shiftMap (a i)))
  have eF (K : ℕ) (z : Cell → G) : F K z = ∏ i ∈ Finset.range K, (1 - f (shift (a i) z)) :=
    ContinuousMap.prod_apply _ _ _
  simp only [← eF]
  induction K with
  | zero => simp [F]
  | succ K ih =>
    have F0 (z : Cell → G) : 0 ≤ F K z := by
      rw [eF]
      exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (f1 _)
    have reads {x y : Cell → G} (l : ∀ i < K, ∀ e ∈ E, x (moved (a i) e) = y (moved (a i) e)) :
        F K x = F K y := by
      rw [eF,eF]
      exact Finset.prod_congr rfl fun i hi =>
        congrArg (1 - ·) (u _ _ (l i (Finset.mem_range.mp hi)))
    have w : Uses ((Finset.range K).biUnion fun i => E.image (moved (a i))) (F K) :=
      fun x y l => reads fun i hi e he => l _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_range.mpr hi,Finset.mem_image_of_mem _ he⟩)
    have k : ∀ e ∈ E, ∀ x y, F K (Function.update x (moved (a K) e) y) = F K x :=
      fun e he x y => reads fun i hi j hj => Function.update_of_ne (fun q =>
        Finset.disjoint_left.mp (d i K hi.ne) (Finset.mem_image_of_mem _ hj)
          (Finset.mem_image.mpr ⟨e,he,q.symm⟩)) _ _
    have cs := shift_cont (G := G) (a K)
    have cf := (F K).continuous
    have split : ∫ z, F (K+1) z ∂P.map axial =
        ∫ z, F K z ∂P.map axial - ∫ z, F K z * f (shift (a K) z) ∂P.map axial := by
      rw [← integral_sub (whole_int _ cf) (whole_int _ (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [eF,Finset.prod_range_succ,← eF]
      ring
    have less : δ * ∫ z, F K z ∂P.map axial ≤ ∫ z, F K z * g (shift (a K) z) ∂P.map axial := by
      rw [← integral_const_mul]
      refine integral_mono (whole_int _ (by fun_prop)) (whole_int _ (by fun_prop)) fun z => ?_
      dsimp only
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (low _) (F0 z)
    rw [split,hg (a K) _ (F K) w k,pow_succ']
    have m := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr one)
    linarith only [m,less]

/-- **Many separate trials do not all fail.** -/
theorem _root_.Theory.WilsonVacuum.Limit.rare (h : Limit R ν β P) {E : Finset Cell}
    (hE : ∀ e ∈ E, e.2 ≠ 0) {f : C(Cell → G,ℝ)} (u : Uses E f) (f0 : ∀ z, 0 ≤ f z)
    (f1 : ∀ z, f z ≤ 1) {z₀ : Cell → G} (p : 0 < f z₀) (a : ℕ → Axis → ℤ)
    (d : ∀ i j, i ≠ j → Disjoint (E.image (moved (a i))) (E.image (moved (a j)))) :
    Tendsto (fun K : ℕ => ∫ z, ∏ i ∈ Finset.range K, (1 - f (shift (a i) z)) ∂P.map axial)
      atTop (𝓝 0) := by
  obtain ⟨c,c0,c1,b⟩ := h.rare_rate hE u f0 f1 p
  exact squeeze_zero (fun K => integral_nonneg fun z => Finset.prod_nonneg fun i _ =>
    sub_nonneg.mpr (f1 _)) (b a d) (tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1)

end

end
end Theory.WilsonScreening
