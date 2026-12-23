import math.WilsonAxialCut
import math.WilsonFrobenius

/-!
# Forms across the slices 0 and 1

The slices 1, 2, … of the axial law and the slices 0, -1, … are coupled by the plaquettes
between the times 0 and 1. Let E be a finite set of links at time 1. The variable `agree E` is
1 plus the sum over E of 1 + Re tr / N of these plaquettes. Two facts are proved for every
positive definite kernel q of the later slices. The form q stays nonnegative with the extra
weight exp(-β agree E) (`Limit.fold_weighted`). And this weight makes powers of `agree E` harmless:
the form with agree^n exp(-β agree) is at most n!/βⁿ times the form of q (`Limit.fold_term`). The
constant does not depend on q or on E.
-/

set_option autoImplicit false

namespace Theory.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] {K V M : X → X → ℝ}

/-- `Squares.term_le` with a positive definite factor. -/
theorem Squares.term_weighted (m : Squares M) (v : Squares V) (k : Squares K) (n : ℕ)
    {F : X → ℝ} (hf : Continuous F) :
    ∫ p : X × X, F p.1 * F p.2 * (M p.1 p.2 *
        (V p.1 p.2 ^ n / (Nat.factorial n : ℝ) * exp (K p.1 p.2))) ∂μ.prod μ ≤
      ∫ p : X × X, F p.1 * F p.2 * (M p.1 p.2 *
        (exp (V p.1 p.2) * exp (K p.1 p.2))) ∂μ.prod μ := by
  have cF : Continuous fun p : X × X => F p.1 * F p.2 :=
    (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have c1 : Continuous fun p : X × X => V p.1 p.2 ^ n / (Nat.factorial n : ℝ) *
      exp (K p.1 p.2) := ((v.cont.pow n).div_const _).mul k.cont.rexp
  have c2 : Continuous fun p : X × X => exp (V p.1 p.2) * exp (K p.1 p.2) :=
    v.cont.rexp.mul k.cont.rexp
  induction m with
  | basic f c =>
    refine (Eq.trans_le ?_ (v.term_le μ k n (hf.mul c))).trans_eq ?_ <;>
      exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only [Pi.mul_apply]; ring)
  | @add A E a b ih ik =>
    have i {Q : X → X → ℝ} (q : Squares Q) {r : X × X → ℝ} (cr : Continuous r) :
        Integrable (fun p : X × X => F p.1 * F p.2 * (Q p.1 p.2 * r p)) (μ.prod μ) :=
      (cF.mul (q.cont.mul cr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [add_mul,mul_add]
    have l := integral_add (i a c1) (i b c1)
    have r := integral_add (i a c2) (i b c2)
    exact l.trans_le ((add_le_add ih ik).trans_eq r.symm)

end
end Theory.WilsonTransfer

namespace Theory.WilsonAxial
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonStrongCoupling Theory.WilsonCharge Theory.WilsonFrobenius
open Theory.WilsonMidplane Theory.WilsonMirror
noncomputable section

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (R : Colour G N)

/-- One plus the sum of 1 + Re tr / N over the links of E, for two slices. -/
def agree (E : Finset Cell) (a b : Cell → G) : ℝ :=
  1 + ∑ e ∈ E, (1 + R.trace (a e * (b e)⁻¹))

theorem agree_squares (E : Finset Cell) : Squares (agree R E) := by
  have a (e : Cell) : Squares fun a b : Cell → G => 1 + R.trace (a e * (b e)⁻¹) :=
    (Squares.constant zero_le_one).add
      (R.squares (u := fun x : Cell → G => x e) (continuous_apply e))
  exact (Squares.constant zero_le_one).add (Squares.sum E _ a)

/-- A kernel of the links S. -/
def Reads (S : Finset Cell) (q : (Cell → G) → (Cell → G) → ℝ) : Prop :=
  ∀ a a' b b', (∀ e ∈ S, a e = a' e) → (∀ e ∈ S, b e = b' e) → q a b = q a' b'

theorem agree_reads (E : Finset Cell) : Reads E (agree R E) := fun a a' b b' h k =>
  congrArg (1 + ·) (Finset.sum_congr rfl fun e he => by rw [h e he,k e he])

omit [Group G] [TopologicalSpace G] in
theorem Reads.mono {S T : Finset Cell} (h : S ⊆ T) {q : (Cell → G) → (Cell → G) → ℝ}
    (u : Reads S q) : Reads T q := fun a a' b b' x y =>
  u a a' b b' (fun e he => x e (h he)) fun e he => y e (h he)

end

section
variable [Extra] {L : ℕ} [NeZero L] {H : ℕ}
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N) (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- **The axial law as a form.** The plaquettes at the links of E are written out. -/
theorem cut_form (hL : L = 2*H) (hH : 1 ≤ H) {β : ℝ} (hb : 0 ≤ β) {E : Finset Cell}
    (hE : ∀ e ∈ E, e.1 0 = 1 ∧ e.2 ≠ 0) (inj : Set.InjOn (wrap L) (E : Set Cell)) :
    ∃ (c : ℝ) (w : (Link L → G) → ℝ) (K : (Link L → G) → (Link L → G) → ℝ), 0 < c ∧
      Continuous w ∧ (∀ x, 0 ≤ w x) ∧ Squares K ∧
      ∀ (S : Finset Cell) (q : (Cell → G) → (Cell → G) → ℝ),
        (∀ e ∈ S, e.2 ≠ 0 ∧ 1 ≤ e.1 0 ∧ e.1 0 ≤ H) → Reads S q →
        (Continuous fun p : (Cell → G) × (Cell → G) => q p.1 p.2) →
        ∫ x, q (axial (unroll L x)) (fold (axial (unroll L x))) ∂law R ν L β =
          c * ∫ p : (Link L → G) × (Link L → G), w p.1 * w p.2 *
            (q (axial (unroll L p.1)) (axial (unroll L p.2)) *
              (Real.exp (β * agree R E (axial (unroll L p.1)) (axial (unroll L p.2))) *
                Real.exp (K p.1 p.2)))
              ∂(Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν) := by
  classical
  let X := Link L → G
  let μ : Measure X := Measure.pi fun _ => ν
  let d := WilsonResampling.density (energy (L := L) R β)
  have hd : ∀ x, 0 < d x := WilsonResampling.density_pos _
  have hZ := WilsonResampling.partition_pos μ d hd
  let q (e : Cell) : Site L × Plane :=
    Theory.WilsonPair.wrapFace L (e.1 - unit 0,WilsonCurrent.plaq e)
  have qi : Set.InjOn q (E : Set Cell) := by
    intro e he i hi h
    refine inj he hi (Prod.ext ?_ ?_)
    · have a := congrArg (fun p : Site L × Plane => p.1) h
      change wrapSite L (e.1 - unit 0) = wrapSite L (i.1 - unit 0) at a
      rw [wrap_sub,wrap_sub] at a
      exact sub_left_injective a
    have a := congrArg (fun p : Site L × Plane => p.2.val.2) h
    change (WilsonCurrent.plaq e).val.2 = (WilsonCurrent.plaq i).val.2 at a
    rwa [WilsonCurrent.plaq_snd (hE e he).2,WilsonCurrent.plaq_snd (hE i hi).2] at a
  let D := E.image q
  let r (x y : X) (p : Site L × Plane) : ℝ := R.trace (wing H x p * (wing H y p)⁻¹)
  let K (x y : X) : ℝ := β * ∑ p ∈ Dᶜ, r x y p
  have sK : Squares K := (Squares.sum Dᶜ (fun p x y => r x y p) fun p =>
    R.squares ((continuous_apply p).comp (wing_cont H))).scale hb
  let w (x : X) : ℝ := Real.exp (-WilsonMidplane.cost R H β x)
  let U (x : X) : Cell → G := axial (unroll L x)
  let c : ℝ := Real.exp (-β * (Fintype.card (Site L × Plane) + 1 + E.card))
  have ker (x y : X) : R.kernel β (wing H x) (wing H y) =
      c * (Real.exp (β * agree R E (U x) (U y)) * Real.exp (K x y)) := by
    have s : R.interaction (wing H x) (wing H y) = ∑ p ∈ D, r x y p + ∑ p ∈ Dᶜ, r x y p :=
      (Finset.sum_add_sum_compl D _).symm
    have t : ∑ p ∈ D, r x y p = ∑ e ∈ E, R.trace (U x e * (U y e)⁻¹) := by
      rw [Finset.sum_image qi]
      refine Finset.sum_congr rfl fun e he => ?_
      have z : (e.1 - unit 0) 0 = 0 := by simp [unit,(hE e he).1]
      have k (x : X) : wing H x (q e) = U x e := by
        have a := wing_axial (H := H) x (e := (e.1 - unit 0,e.2)) z (hE e he).2
        rwa [sub_add_cancel] at a
      simp only [r,k]
    rw [Colour.kernel,← Real.exp_add,← Real.exp_add,s,t]
    congr 1
    simp only [K,agree,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  refine ⟨(∫ x, d x ∂μ)⁻¹ * c,w,K,mul_pos (inv_pos.mpr hZ) (Real.exp_pos _),
    (cost_cont R H β).neg.rexp,fun x => (Real.exp_pos _).le,sK,fun S f hS hf cf => ?_⟩
  have cv := fold_cont (G := G)
  have key := join_law R ν hL hH β (S := S ∪ S.image opp)
    (Ψ := ⟨fun z => f z (fold z),cf.comp (continuous_id.prodMk cv)⟩) (fun e he => by
      rcases Finset.mem_union.mp he with he | he
      · have := hS e he
        exact ⟨this.1,by omega,this.2.2⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have a := hS i hi
      have b := opp_time i
      exact ⟨a.1,by omega,by omega⟩) (fun x y h => hf _ _ _ _
        (fun e he => h e (Finset.mem_union_left _ he))
        fun e he => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))
  refine key.trans ?_
  rw [mul_assoc]
  refine congrArg (fun t : ℝ => (∫ x, d x ∂μ)⁻¹ * t) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e : f (join (U p.1) (U p.2)) (fold (join (U p.1) (U p.2))) = f (U p.1) (U p.2) := by
    rw [fold_join]
    exact hf _ _ _ _ (fun e he => join_up _ _ (hS e he).2.1)
      fun e he => join_up _ _ (hS e he).2.1
  change halves R H β p * f (join (U p.1) (U p.2)) (fold (join (U p.1) (U p.2))) = _
  rw [e,halves,ker]
  simp only [w,U]
  ring

variable {R ν} {β : ℝ} {P : Measure (Cell → G)}

omit [Nonempty N] in
omit [ν.IsHaarMeasure] in
omit [CompactSpace G] [T2Space G] [IsProbabilityMeasure ν] in
theorem _root_.Theory.WilsonVacuum.Limit.axial_tends (h : Limit R ν β P) :
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ ∀ f : (Cell → G) → ℝ, Continuous f →
      Tendsto (fun n : ℕ => ∫ x, f (axial (unroll (2*n+1+1) x)) ∂law R ν (2*n+1+1) β) l
        (𝓝 (∫ z, f z ∂P.map axial)) := by
  obtain ⟨l,nb,hl,t⟩ := h.tends
  have ca := axial_cont (G := G)
  refine ⟨l,nb,hl,fun f hf => ?_⟩
  rw [axial_mean hf]
  exact (t ⟨fun x => f (axial x),hf.comp ca⟩).congr fun n => torus_integral R ν _ _

/-- A set of links fits into all large tori. -/
theorem fits {S : Finset Cell} {n : ℕ} (hn : S.sup size ≤ n) {e : Cell} (he : e ∈ S) :
    e.1 0 ≤ ((n+1 : ℕ) : ℤ) := by
  have a := coord_le e 0
  have b := (Finset.le_sup (f := size) he).trans hn
  push_cast
  omega

/-- The two halves are equivalent. -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_swap (h : Limit R ν β P) (hb : 0 ≤ β)
    {S : Finset Cell} (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ 1 ≤ e.1 0) {q : (Cell → G) → (Cell → G) → ℝ}
    (cq : Continuous fun p : (Cell → G) × (Cell → G) => q p.1 p.2) (rq : Reads S q) :
    ∫ z, q z (fold z) ∂P.map axial = ∫ z, q (fold z) z ∂P.map axial := by
  obtain ⟨l,nb,hl,t⟩ := h.axial_tends
  have cv := fold_cont (G := G)
  refine tendsto_nhds_unique (t _ (cq.comp (continuous_id.prodMk cv)))
    ((t _ (cq.comp (cv.prodMk continuous_id))).congr' ?_)
  filter_upwards [hl (eventually_ge_atTop (S.sup size))] with n hn
  obtain ⟨c,w,K,_,_,_,sK,f⟩ := cut_form (L := 2*n+1+1) (H := n+1) R ν (by omega) (by omega) hb
    (E := ∅) (by simp) (by simp)
  have hT : ∀ e ∈ S, e.2 ≠ 0 ∧ 1 ≤ e.1 0 ∧ e.1 0 ≤ ((n+1 : ℕ) : ℤ) := fun e he =>
    ⟨(hS e he).1,(hS e he).2,fits hn he⟩
  have a := f S q hT rq cq
  have b := f S (fun x y => q y x) hT (fun a a' b b' x y => rq b b' a a' y x)
    (cq.comp continuous_swap)
  refine b.trans (Eq.trans ?_ a.symm)
  refine congrArg (c * ·) ?_
  rw [← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  rw [sK.symmetric p.2 p.1,(agree_squares R ∅).symmetric (axial (unroll _ p.2))]
  ring

/-- **The weight of finitely many plaquettes may be removed.** -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_weighted (h : Limit R ν β P) (hb : 0 ≤ β)
    {E S : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 1 ∧ e.2 ≠ 0)
    (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ 1 ≤ e.1 0) {q : (Cell → G) → (Cell → G) → ℝ} (sq : Squares q)
    (rq : Reads S q) :
    0 ≤ ∫ z, q z (fold z) * Real.exp (-β * agree R E z (fold z)) ∂P.map axial := by
  classical
  obtain ⟨l,nb,hl,t⟩ := h.axial_tends
  have cv := fold_cont (G := G)
  have ca := axial_cont (G := G)
  have cA := (agree_squares R E).cont
  have cf : Continuous fun p : (Cell → G) × (Cell → G) =>
      q p.1 p.2 * Real.exp (-β * agree R E p.1 p.2) :=
    sq.cont.mul (cA.const_mul _).rexp
  refine ge_of_tendsto (t _ (cf.comp (continuous_id.prodMk cv))) ?_
  filter_upwards [hl (eventually_ge_atTop ((E ∪ S).sup size))] with n hn
  have hE' : E.sup size ≤ n := (Finset.sup_mono Finset.subset_union_left).trans hn
  obtain ⟨c,w,K,hc,cw,_,sK,f⟩ := cut_form (L := 2*n+1+1) (H := n+1) R ν (by omega) (by omega) hb
    hE (WilsonCurrent.wrap_injOn hE')
  have cu := unroll_cont (G := G) (2*n+1+1)
  refine le_of_le_of_eq ?_ (f (E ∪ S) (fun a b => q a b * Real.exp (-β * agree R E a b))
    (fun e he => ?_) (fun a a' b b' x y => ?_) cf).symm
  · refine mul_nonneg hc.le ?_
    refine ((squares_comp sq (ca.comp cu)).weighted (Measure.pi fun _ => ν) sK cw).trans_eq
      (integral_congr_ae (Eventually.of_forall fun p => ?_))
    dsimp only [Function.comp_apply]
    congr 1
    rw [mul_assoc,← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,neg_mul,neg_add_cancel,
      Real.exp_zero,one_mul]
  · have k := fits hn he
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨(hE e he).2,by have := (hE e he).1; omega,k⟩
    exact ⟨(hS e he).1,(hS e he).2,k⟩
  dsimp only
  rw [rq.mono Finset.subset_union_right a a' b b' x y,
    (agree_reads R E).mono Finset.subset_union_left a a' b b' x y]

/-- **Powers of `agree` are harmless.** The constant depends on β and the power only. -/
theorem _root_.Theory.WilsonVacuum.Limit.fold_term (h : Limit R ν β P) (hb : 0 ≤ β)
    {E S : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 1 ∧ e.2 ≠ 0)
    (hS : ∀ e ∈ S, e.2 ≠ 0 ∧ 1 ≤ e.1 0) {q : (Cell → G) → (Cell → G) → ℝ} (sq : Squares q)
    (rq : Reads S q) (k : ℕ) :
    β^k / (Nat.factorial k : ℝ) * ∫ z, q z (fold z) *
        (agree R E z (fold z) ^ k * Real.exp (-β * agree R E z (fold z))) ∂P.map axial ≤
      ∫ z, q z (fold z) ∂P.map axial := by
  classical
  obtain ⟨l,nb,hl,t⟩ := h.axial_tends
  have cv := fold_cont (G := G)
  have ca := axial_cont (G := G)
  have cA := (agree_squares R E).cont
  have cf : Continuous fun p : (Cell → G) × (Cell → G) =>
      q p.1 p.2 * (agree R E p.1 p.2 ^ k * Real.exp (-β * agree R E p.1 p.2)) :=
    sq.cont.mul ((cA.pow k).mul (cA.const_mul _).rexp)
  refine le_of_tendsto_of_tendsto ((t _ (cf.comp (continuous_id.prodMk cv))).const_mul _)
    (t _ (sq.cont.comp (continuous_id.prodMk cv))) ?_
  filter_upwards [hl (eventually_ge_atTop ((E ∪ S).sup size))] with n hn
  have hE' : E.sup size ≤ n := (Finset.sup_mono Finset.subset_union_left).trans hn
  obtain ⟨c,w,K,hc,cw,_,sK,f⟩ := cut_form (L := 2*n+1+1) (H := n+1) R ν (by omega) (by omega) hb
    hE (WilsonCurrent.wrap_injOn hE')
  have cu := unroll_cont (G := G) (2*n+1+1)
  have hT : ∀ e ∈ E ∪ S, e.2 ≠ 0 ∧ 1 ≤ e.1 0 ∧ e.1 0 ≤ ((n+1 : ℕ) : ℤ) := fun e he => by
    have k := fits hn he
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨(hE e he).2,by have := (hE e he).1; omega,k⟩
    exact ⟨(hS e he).1,(hS e he).2,k⟩
  have rq' := rq.mono (Finset.subset_union_right (s₁ := E))
  have rA := (agree_reads R E).mono (Finset.subset_union_left (s₂ := S))
  have left := f (E ∪ S) (fun a b => q a b *
    (agree R E a b ^ k * Real.exp (-β * agree R E a b))) hT (fun a a' b b' x y => by
      dsimp only
      rw [rq' a a' b b' x y,rA a a' b b' x y]) cf
  have right := f (E ∪ S) q hT rq' sq.cont
  have a := (squares_comp sq (ca.comp cu)).term_weighted (Measure.pi fun _ => ν)
    ((squares_comp (agree_squares R E) (ca.comp cu)).scale hb) sK k cw
  change β^k / _ * ∫ x, q (axial (unroll _ x)) (fold (axial (unroll _ x))) * _ ∂_ ≤
    ∫ x, q (axial (unroll _ x)) (fold (axial (unroll _ x))) ∂_
  dsimp only [Function.comp_apply,id] at left ⊢
  rw [left,right,mul_left_comm,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (integral_congr_ae
    (Eventually.of_forall fun p => ?_)) a) hc.le
  dsimp only [Function.comp_apply]
  have e (t : ℝ) : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  rw [mul_pow]
  linear_combination (β^k / (Nat.factorial k : ℝ) * (w p.1 * w p.2) *
    q (axial (unroll _ p.1)) (axial (unroll _ p.2)) *
      agree R E (axial (unroll _ p.1)) (axial (unroll _ p.2)) ^ k * Real.exp (K p.1 p.2)) *
        e (agree R E (axial (unroll _ p.1)) (axial (unroll _ p.2)))

end

end
end Theory.WilsonAxial
