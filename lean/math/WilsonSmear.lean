import math.WilsonField
import math.WilsonSize
import math.WilsonCurrent
import math.WilsonPairNoise

/-!
# One step along an axis is not worse than independent noise

Let y be the field of unitary matrices of a limit state and let y' be the next slice along the axis
a, carried back along the links of this axis (`next`). Let F and H be nonnegative gauge invariant
functions of two fields with

  F(u,v) ≤ H(w,u) + H(w,v)      for all fields u, v, w.

Then the mean of F(y,y') is at most twice the mean of H(y g,y), where the g are independent random
unitary matrices, one for each link (`Limit.one_step`). Their law depends only on the coupling and
on the size of the matrices. It is symmetric, and g - 1 has the size of β^(-1/2).

For the proof the Gaussian weight of two neighbouring slices is written as a mean of products by
means of an additional variable z. Given z the two slices are independent with the same law. A third
copy of the slice, reflected at z, is the first slice with independent Gaussian noise.
-/

set_option autoImplicit false

namespace Theory.WilsonSmear
open Finset MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonCayley Theory.WilsonSize Theory.WilsonField
open Theory.WilsonGaussLaw Theory.WilsonPairNoise Theory.WilsonCurrent
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N]

/-- The field y with the factors g on the links E. -/
def dress {E : Finset Cell} (g : E → Uni N) (y : Cell → Uni N) : Cell → Uni N :=
  fun e => if h : e ∈ E then y e * g ⟨e,h⟩ else y e

/-- A function of two fields which does not depend on the gauge and uses only the links E. -/
def Pairing (E : Finset Cell) (F : (Cell → Uni N) → (Cell → Uni N) → ℝ) : Prop :=
  (∀ h u v, F (regauge h u) (regauge h v) = F u v) ∧
    ∀ u u' v v' : Cell → Uni N, (∀ e ∈ E, u e = u' e) → (∀ e ∈ E, v e = v' e) → F u v = F u' v'

end

/-! ## Gauge invariant functions of finitely many links -/

section
variable [Extra] {N ι : Type} [Fintype N] [DecidableEq N]

/-- The matrices on the links c. -/
def pick (c : ι → Cell) (y : Cell → Uni N) : ι → Uni N := fun i => y (c i)

/-- A change of gauge for the matrices on the links c. -/
def shear (c : ι → Cell) (h : (Axis → ℤ) → Uni N) (s : ι → Uni N) : ι → Uni N :=
  fun i => h (c i).1 * s i * (h ((c i).1 + unit (c i).2))⁻¹

theorem pick_regauge (c : ι → Cell) (h : (Axis → ℤ) → Uni N) (y : Cell → Uni N) :
    pick c (regauge h y) = shear c h (pick c y) := rfl

/-- A function of the matrices on the links c which does not depend on the gauge. -/
def Blind (c : ι → Cell) (F : (ι → Uni N) → (ι → Uni N) → ℝ) : Prop :=
  ∀ h s t, F (shear c h s) (shear c h t) = F s t

theorem pick_cont (c : ι → Cell) : Continuous (pick (N := N) c) :=
  continuous_pi fun i => continuous_apply (c i)

variable [Fintype ι] [Nonempty N]

/-- The mean over the noise does not depend on the gauge. -/
theorem noise_blind {c : ι → Cell} {H : (ι → Uni N) → (ι → Uni N) → ℝ}
    (cH : Continuous (Function.uncurry H)) (bH : Blind c H) {r : ℝ} (hr : 0 < r)
    (h : (Axis → ℤ) → Uni N) (s : ι → Uni N) :
    ∫ g, H (shear c h s * g) (shear c h s) ∂Measure.pi (fun _ => kick N r) =
      ∫ g, H (s * g) s ∂Measure.pi (fun _ => kick N r) := by
  have := kick_prob (N := N) hr
  let k (i : ι) : Uni N := (h ((c i).1 + unit (c i).2))⁻¹
  let τ (g : ι → Uni N) : ι → Uni N := fun i => k i * g i * (k i)⁻¹
  have hτ : MeasurePreserving τ (Measure.pi fun _ => kick N r) (Measure.pi fun _ => kick N r) :=
    measurePreserving_pi _ _ fun i => kick_turn r (k i)
  have cs : Continuous fun g : ι → Uni N => H (s * g) s :=
    cH.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have i := integral_map (μ := Measure.pi fun _ : ι => kick N r) hτ.measurable.aemeasurable
    (f := fun g => H (s * g) s) cs.aestronglyMeasurable
  rw [hτ.map_eq] at i
  rw [i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have e : shear c h s * g = shear c h (s * τ g) := by
    funext i
    simp only [shear,Pi.mul_apply,τ,k]
    group
  change H (shear c h s * g) (shear c h s) = H (s * τ g) s
  rw [e,bH]

end

/-! ## Two neighbouring slices of a torus -/

section
variable [Extra]
variable {L : ℕ} [NeZero L] {M : ℕ} {G N ι : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] [Fintype ι]
  (R : Colour G N) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

/-- The noise on a link at the coupling β. -/
def jolt (N : Type) [Fintype N] [DecidableEq N] [Nonempty N] (β : ℝ) : Measure (Uni N) :=
  kick N (4*(β / Fintype.card N / 2))

/-- The comparison on a torus of even side, for links of the slice x_0 = 0. -/
theorem torus_step (hL : L = 2*M) (hM : 1 ≤ M) {β : ℝ} (hb : 0 < β) {c : ι → Cell}
    (ic : Function.Injective c) (hc : ∀ i, (c i).1 0 = 0 ∧ (c i).2 ≠ 0)
    (inj : Set.InjOn (wrap L) (Set.range c)) {F H : (ι → Uni N) → (ι → Uni N) → ℝ}
    (cF : Continuous (Function.uncurry F)) (cH : Continuous (Function.uncurry H))
    (bF : Blind c F) (bH : Blind c H) (F0 : ∀ s t, 0 ≤ F s t) (H0 : ∀ s t, 0 ≤ H s t)
    (h : ∀ r s t, F s t ≤ H r s + H r t) :
    ∫ x, F (pick c (field R (unroll L x))) (pick c (next 0 (field R (unroll L x))))
      ∂law R ν L β ≤ 2 * ∫ x, ∫ g, H (pick c (field R (unroll L x)) * g)
        (pick c (field R (unroll L x))) ∂Measure.pi (fun _ => jolt N β) ∂law R ν L β := by
  classical
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b := β / Fintype.card N / 2 with hbd
  have b0 : 0 < b := by positivity
  let E : Finset Cell := Finset.univ.image c
  have hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hc i
  have mE (i : ι) : c i ∈ E := Finset.mem_image_of_mem c (Finset.mem_univ i)
  obtain ⟨m,w,K,hm,cw,w0,hK,f⟩ := torus_pair R ν hL hM hb.le hE (by simpa [E] using inj)
  have cu := unroll_cont (G := G) L
  have cf := far_cont (G := G)
  let u (x : Link L → G) : ι → Uni N := pick c (field R (far (unroll L x)))
  have cpf : Continuous fun a : Cell → G => pick c (field R a) := (pick_cont c).comp (field_cont R)
  have cuu : Continuous u := cpf.comp (cf.comp cu)
  let T (s : ι → Uni N) : ℝ := ∫ g, H (s * g) s ∂Measure.pi (fun _ => jolt N β)
  have cT : Continuous T := noise_cont _ (by positivity) continuous_id cH
  have one := f ⟨fun p => F (pick c (field R p.1)) (pick c (field R p.2)),
      cF.comp ((cpf.comp continuous_fst).prodMk (cpf.comp continuous_snd))⟩ (fun k a a' => by
        change F (pick c (field R (regauge k a))) (pick c (field R (regauge k a'))) =
          F (pick c (field R a)) (pick c (field R a'))
        rw [field_regauge,field_regauge,pick_regauge,pick_regauge,bF])
    (fun a a' d d' p q => by
      change F (pick c (field R a)) (pick c (field R d)) =
        F (pick c (field R a')) (pick c (field R d'))
      have e1 : pick c (field R a) = pick c (field R a') :=
        funext fun i => congrArg (up R) (p (c i) (mE i))
      have e2 : pick c (field R d) = pick c (field R d') :=
        funext fun i => congrArg (up R) (q (c i) (mE i))
      rw [e1,e2])
  have two := f ⟨fun p => T (pick c (field R p.1)),cT.comp (cpf.comp continuous_fst)⟩
    (fun k a a' => by
      change T (pick c (field R (regauge k a))) = T (pick c (field R a))
      rw [field_regauge,pick_regauge]
      exact noise_blind cH bH (by positivity) _ _)
    (fun a a' d d' p q => by
      have e1 : pick c (field R a) = pick c (field R a') :=
        funext fun i => congrArg (up R) (p (c i) (mE i))
      change T (pick c (field R a)) = T (pick c (field R a'))
      rw [e1])
  have J (p : (Link L → G) × (Link L → G)) : w p.1 * w p.2 * Real.exp (K p.1 p.2) *
      Real.exp (-(β / Fintype.card N / 2) * ∑ e ∈ E,
        ‖R.ρ (far (unroll L p.1) e) - R.ρ (far (unroll L p.2) e)‖^2) = joint b w K u p := by
    rw [Finset.sum_image fun i _ j _ k => ic k]
    rfl
  simp only [J] at one two
  have k := pair_bound (Measure.pi fun _ : Link L => ν) b0 cw w0 hK cuu cF cH F0 H0 h
  have l1 : ∫ x, F (pick c (field R (unroll L x))) (pick c (next 0 (field R (unroll L x))))
      ∂law R ν L β = m * ∫ p, joint b w K u p * F (u p.2) (u p.1)
        ∂(Measure.pi fun _ : Link L => ν).prod (Measure.pi fun _ : Link L => ν) := by
    have e (z : Cell → G) : next 0 (field R z) = field R (far z) := (field_next R 0 z).symm
    simp only [e]
    exact one
  have l2 : ∫ x, T (pick c (field R (unroll L x))) ∂law R ν L β =
      m * ∫ p, joint b w K u p * T (u p.2)
        ∂(Measure.pi fun _ : Link L => ν).prod (Measure.pi fun _ : Link L => ν) := two
  change _ ≤ 2 * ∫ x, T (pick c (field R (unroll L x))) ∂law R ν L β
  rw [l1,l2]
  refine (mul_le_mul_of_nonneg_left k hm.le).trans_eq ?_
  exact mul_left_comm _ _ _

end

/-! ## Infinite volume -/

section
variable [Extra] {G N ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype ι] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- The comparison for a limit state, for links of the slice x_0 = 0. -/
theorem limit_step (l : Limit R ν β P) (hb : 0 < β) {c : ι → Cell} (ic : Function.Injective c)
    (hc : ∀ i, (c i).1 0 = 0 ∧ (c i).2 ≠ 0) {F H : (ι → Uni N) → (ι → Uni N) → ℝ}
    (cF : Continuous (Function.uncurry F)) (cH : Continuous (Function.uncurry H))
    (bF : Blind c F) (bH : Blind c H) (F0 : ∀ s t, 0 ≤ F s t) (H0 : ∀ s t, 0 ≤ H s t)
    (h : ∀ r s t, F s t ≤ H r s + H r t) :
    ∫ x, F (pick c (field R x)) (pick c (next 0 (field R x))) ∂P ≤
      2 * ∫ x, ∫ g, H (pick c (field R x) * g) (pick c (field R x))
        ∂Measure.pi (fun _ => jolt N β) ∂P := by
  classical
  obtain ⟨q,nb,hq,t⟩ := l.tends
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cpf : Continuous fun a : Cell → G => pick c (field R a) := (pick_cont c).comp (field_cont R)
  have e (z : Cell → G) : next 0 (field R z) = field R (far z) := (field_next R 0 z).symm
  let f : C(Cell → G,ℝ) := ⟨fun x => F (pick c (field R x)) (pick c (field R (far x))),
    cF.comp (cpf.prodMk (cpf.comp far_cont))⟩
  let k : C(Cell → G,ℝ) := ⟨fun x => ∫ g, H (pick c (field R x) * g) (pick c (field R x))
    ∂Measure.pi (fun _ => jolt N β),noise_cont _ (by positivity) cpf cH⟩
  simp only [e]
  refine le_of_tendsto_of_tendsto (t f) ((t k).const_mul 2) ?_
  filter_upwards [(Filter.eventually_ge_atTop
    ((Finset.univ.image c).sup size)).filter_mono hq] with n hn
  rw [torus_integral,torus_integral]
  have a := torus_step R ν (L := 2*n+1+1) (M := n+1) (by ring) (by omega) hb ic hc
    ((wrap_injOn hn).mono (by simp)) cF cH bF bH F0 H0 h
  simp only [e] at a
  exact a

end

/-! ## Exchange of the axes -/

section
variable [Extra]

theorem unit_turn (σ : Equiv.Perm Axis) (v : Axis → ℤ) (k : Axis) :
    (v + unit k) ∘ σ = v ∘ σ + unit (σ.symm k) := by
  funext j
  simp only [Pi.add_apply,Function.comp_apply,unit,Pi.single_apply]
  exact congrArg (v (σ j) + ·) (if_congr (by rw [Equiv.eq_symm_apply]) rfl rfl)

/-- The links E after the exchange of the axes 0 and a. -/
def turned (a : Axis) {E : Finset Cell} (e : E) : Cell := relabel (swap a) e.1

theorem turned_inj (a : Axis) (E : Finset Cell) : Function.Injective (turned a (E := E)) :=
  (relabel (swap a)).injective.comp Subtype.val_injective

theorem turned_slice {a : Axis} {E : Finset Cell} (hE : ∀ e ∈ E, e.1 a = 0 ∧ e.2 ≠ a) (e : E) :
    (turned a e).1 0 = 0 ∧ (turned a e).2 ≠ 0 := by
  obtain ⟨h,k⟩ := hE e.1 e.2
  refine ⟨?_,fun q => k ?_⟩
  · change e.1.1 (swap a 0) = 0
    rwa [Equiv.swap_apply_left]
  · change (swap a).symm e.1.2 = 0 at q
    rwa [Equiv.symm_apply_eq,Equiv.swap_apply_left] at q

theorem next_turn {H : Type} [Group H] (a : Axis) (y : Cell → H) (e : Cell) :
    next a (WilsonVacuum.turn (swap a) y) e = next 0 y (relabel (swap a) e) := by
  have h : (swap a).symm a = 0 := by rw [Equiv.symm_apply_eq,Equiv.swap_apply_left]
  rw [next_apply,next_apply]
  simp only [WilsonVacuum.turn,relabel,Equiv.coe_fn_mk,unit_turn,h]

variable {N : Type} [Fintype N] [DecidableEq N]

/-- Continuation of a family on the links E by the matrix 1. -/
def extend (E : Finset Cell) (s : E → Uni N) : Cell → Uni N :=
  fun e => if h : e ∈ E then s ⟨e,h⟩ else 1

theorem extend_cont (E : Finset Cell) : Continuous (extend (N := N) E) := by
  refine continuous_pi fun e => ?_
  unfold extend
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem extend_mem {E : Finset Cell} (s : E → Uni N) {e : Cell} (h : e ∈ E) :
    extend E s e = s ⟨e,h⟩ := dite_eq_left h

/-- A pairing as a function of the matrices on the links E. -/
theorem blind_extend {a : Axis} {E : Finset Cell} {F : (Cell → Uni N) → (Cell → Uni N) → ℝ}
    (p : Pairing E F) : Blind (turned a) fun s t => F (extend E s) (extend E t) := by
  intro h s t
  have k (s : E → Uni N) (e : Cell) (he : e ∈ E) : extend E (shear (turned a) h s) e =
      regauge (fun v => h (v ∘ swap a)) (extend E s) e := by
    rw [extend_mem _ he,regauge_apply,extend_mem _ he,unit_turn]
    rfl
  exact (p.2 _ _ _ _ (k s) (k t)).trans (p.1 _ _ _)

end

section
variable [Extra] {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

omit [Nonempty N] in
/-- The mean of a continuous function does not change when the axes are exchanged. -/
theorem mean_turn (l : Limit R ν β P) (σ : Equiv.Perm Axis) {f : (Cell → G) → ℝ}
    (cf : Continuous f) : ∫ x, f (WilsonVacuum.turn σ x) ∂P = ∫ x, f x ∂P := by
  have k := l.turn σ
  have i := integral_map (μ := P) k.measurable.aemeasurable (f := f) cf.aestronglyMeasurable
  rw [k.map_eq] at i
  exact i.symm

omit [Nonempty N] in
theorem dress_cont {E : Finset Cell} : Continuous fun p : (Cell → Uni N) × (E → Uni N) =>
    dress p.2 p.1 := by
  refine continuous_pi fun e => ?_
  unfold dress
  split_ifs with h
  · exact ((continuous_apply e).comp continuous_fst).mul
      ((continuous_apply _).comp continuous_snd)
  · exact (continuous_apply e).comp continuous_fst

/-- The comparison for a limit state and links of the slice x_a = 0. -/
theorem axis_step (l : Limit R ν β P) (hb : 0 < β) {a : Axis} {E : Finset Cell}
    (hE : ∀ e ∈ E, e.1 a = 0 ∧ e.2 ≠ a) {F H : (Cell → Uni N) → (Cell → Uni N) → ℝ}
    (cF : Continuous F.uncurry) (cH : Continuous H.uncurry) (pF : Pairing E F) (pH : Pairing E H)
    (F0 : ∀ u v, 0 ≤ F u v) (H0 : ∀ u v, 0 ≤ H u v) (h : ∀ u v w, F u v ≤ H w u + H w v) :
    ∫ x, F (field R x) (next a (field R x)) ∂P ≤ 2 * ∫ x, ∫ g : E → Uni N,
      H (dress g (field R x)) (field R x) ∂Measure.pi (fun _ => jolt N β) ∂P := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have : IsProbabilityMeasure (jolt N β) := kick_prob (by positivity)
  have cE := extend_cont (N := N) E
  have cEE : Continuous fun p : (E → Uni N) × (E → Uni N) => (extend E p.1,extend E p.2) :=
    (cE.comp continuous_fst).prodMk (cE.comp continuous_snd)
  have k := limit_step l hb (turned_inj a E) (turned_slice hE)
    (F := fun s t => F (extend E s) (extend E t)) (H := fun s t => H (extend E s) (extend E t))
    (cF.comp cEE) (cH.comp cEE) (blind_extend pF) (blind_extend pH)
    (fun _ _ => F0 _ _) (fun _ _ => H0 _ _) fun r s t => h _ _ _
  have cR := field_cont R
  have cn : Continuous fun x : Cell → G => next a (field R x) := by
    refine continuous_pi fun e => ?_
    have c (d : Cell) : Continuous fun x : Cell → G => field R x d := (continuous_apply d).comp cR
    exact ((c _).mul (c _)).mul (c _).inv
  have cD : Continuous fun x : Cell → G => ∫ g : E → Uni N, H (dress g (field R x)) (field R x)
      ∂Measure.pi (fun _ => jolt N β) := by
    refine average_cont _ ?_
    exact cH.comp ((dress_cont.comp ((cR.comp continuous_fst).prodMk continuous_snd)).prodMk
      (cR.comp continuous_fst))
  rw [← mean_turn l (swap a) (f := fun x => F (field R x) (next a (field R x)))
    (cF.comp (cR.prodMk cn)),← mean_turn l (swap a) cD]
  have e0 (x : Cell → G) (e : Cell) (he : e ∈ E) :
      field R (WilsonVacuum.turn (swap a) x) e = extend E (pick (turned a) (field R x)) e := by
    rw [extend_mem _ he]
    rfl
  have e1 (x : Cell → G) (e : Cell) (he : e ∈ E) :
      next a (field R (WilsonVacuum.turn (swap a) x)) e =
        extend E (pick (turned a) (next 0 (field R x))) e := by
    rw [extend_mem _ he]
    exact next_turn a (field R x) e
  have e2 (x : Cell → G) (g : E → Uni N) (e : Cell) (he : e ∈ E) :
      dress g (field R (WilsonVacuum.turn (swap a) x)) e =
        extend E (pick (turned a) (field R x) * g) e := by
    rw [extend_mem _ he,dress,dite_eq_left he]
    rfl
  have l1 (x : Cell → G) : F (field R (WilsonVacuum.turn (swap a) x))
      (next a (field R (WilsonVacuum.turn (swap a) x))) =
        F (extend E (pick (turned a) (field R x)))
          (extend E (pick (turned a) (next 0 (field R x)))) := pF.2 _ _ _ _ (e0 x) (e1 x)
  have l2 (x : Cell → G) (g : E → Uni N) : H (dress g (field R (WilsonVacuum.turn (swap a) x)))
      (field R (WilsonVacuum.turn (swap a) x)) = H (extend E (pick (turned a) (field R x) * g))
        (extend E (pick (turned a) (field R x))) := pH.2 _ _ _ _ (e2 x g) (e0 x)
  simp only [l1,l2]
  exact k

end

section
open Theory.WilsonFrobenius
variable [Extra]

/-- **One step is not worse than independent noise.** -/
theorem _root_.Theory.WilsonVacuum.Limit.one_step (N : Type) [Fintype N] [DecidableEq N]
    [Nonempty N] : ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 0 < β → ∃ γ : Measure (Uni N),
      IsProbabilityMeasure γ ∧ MeasurePreserving (fun g => g⁻¹) γ γ ∧
      (∀ k : ℕ, 1 ≤ k → Small γ (2*k) (fun g => (g : Matrix N N ℂ) - 1) (C * k * √(1/β))) ∧
      ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
        {R : Colour G N} {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
        {P : Measure (Cell → G)}, Limit R ν β P → ∀ {a : Axis} {E : Finset Cell},
        (∀ e ∈ E, e.1 a = 0 ∧ e.2 ≠ a) → ∀ {F H : (Cell → Uni N) → (Cell → Uni N) → ℝ},
        Continuous F.uncurry → Continuous H.uncurry → Pairing E F → Pairing E H →
        (∀ u v, 0 ≤ F u v) → (∀ u v, 0 ≤ H u v) → (∀ u v w, F u v ≤ H w u + H w v) →
        ∫ x, F (field R x) (next a (field R x)) ∂P ≤
          2 * ∫ x, ∫ g : E → Uni N, H (dress g (field R x)) (field R x) ∂Measure.pi (fun _ => γ) ∂P := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have s0 : 0 < WilsonGaussLaw.spread (Matrix N N ℂ) :=
    one_pos.trans_le (WilsonGaussLaw.spread_one _)
  refine ⟨4*√(WilsonGaussLaw.spread (Matrix N N ℂ) * Fintype.card N),by positivity,fun {β} hb =>
    ⟨jolt N β,kick_prob (by positivity),kick_inv _,fun k hk => ?_,fun l => axis_step l hb⟩⟩
  have c0 : 0 < 4*(β / Fintype.card N / 2) := by positivity
  refine (kick_small c0 hk).mono (le_of_eq ?_)
  have e : 2 * WilsonGaussLaw.spread (Matrix N N ℂ) / (4*(β / Fintype.card N / 2)) =
      WilsonGaussLaw.spread (Matrix N N ℂ) * Fintype.card N * (1/β) := by
    field_simp
    norm_num
  rw [e,Real.sqrt_mul (by positivity)]
  ring

end

end
end Theory.WilsonSmear
