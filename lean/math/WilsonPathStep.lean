import math.WilsonCharge
import math.WilsonWords

/-!
# The one-step bound for means of paths

`hol l x` is the holonomy of the configuration x along a list l of oriented links, and `Route`
says that the links are composable. A weighted mean `average R p l` of the matrices of several
routes with the same ends is an observable with static charges at the ends (`average_charged`).

For routes in the time slice 0 which use no link twice, in every infinite-volume limit at β > 0,

  corr 0 - corr 1 ≤ N/2 · ∑ γ, ∑ δ, p γ p δ ((1 + 2N²/β)^k(γ,δ) - 1)

where k(γ,δ) is the number of common links of the routes γ and δ (`Limit.average_step`).
-/

set_option autoImplicit false

namespace Theory.WilsonPathStep
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCurrent Theory.WilsonCharge
open Theory.WilsonWords
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Holonomies -/

section
variable [Extra]

/-- An oriented link. The value true means the positive direction. -/
abbrev Step := Cell × Bool

def source (a : Step) : Axis → ℤ := if a.2 then a.1.1 else a.1.1 + unit a.1.2
def target (a : Step) : Axis → ℤ := if a.2 then a.1.1 + unit a.1.2 else a.1.1

/-- A list of oriented links which leads from one site to another. -/
inductive Route : (Axis → ℤ) → List Step → (Axis → ℤ) → Prop
  | nil (p : Axis → ℤ) : Route p [] p
  | cons {a : Step} {l : List Step} {q : Axis → ℤ} (h : Route (target a) l q) :
      Route (source a) (a::l) q

theorem Route.append {p q r : Axis → ℤ} {l m : List Step} (h : Route p l q) (k : Route q m r) :
    Route p (l ++ m) r := by
  induction h with
  | nil => exact k
  | cons _ ih => exact Route.cons (ih k)

end

section
variable [Extra]
variable {G : Type} [Group G]

/-- The ordered product along a list of oriented links. -/
def hol : List Step → (Cell → G) → G
  | [], _ => 1
  | a::l, x => (if a.2 then x a.1 else (x a.1)⁻¹) * hol l x

theorem hol_append (l m : List Step) (x : Cell → G) : hol (l ++ m) x = hol l x * hol m x := by
  induction l with
  | nil => simp [hol]
  | cons a l ih => rw [List.cons_append,hol,hol,ih,mul_assoc]

theorem hol_congr {l : List Step} {x y : Cell → G} (h : ∀ a ∈ l, x a.1 = y a.1) :
    hol l x = hol l y := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [hol,hol,h a (by simp),ih fun b hb => h b (by simp [hb])]

theorem Route.gauge {p q : Axis → ℤ} {l : List Step} (r : Route p l q) (h : (Axis → ℤ) → G)
    (x : Cell → G) : hol l (regauge h x) = h p * hol l x * (h q)⁻¹ := by
  induction r with
  | nil p => simp [hol]
  | @cons a l q _ ih =>
    obtain ⟨e,b⟩ := a
    rw [hol,hol,ih,regauge_apply]
    cases b
    · simp only [source,target,Bool.false_eq_true,if_false]
      group
    simp only [source,target,if_true]
    group

variable {N : Type} [TopologicalSpace G] [Fintype N] [DecidableEq N] (R : Colour G N)

theorem hol_word (l : List Step) (x : Cell → G) :
    R.ρ (hol l x) = word l fun e => R.ρ (x e) := by
  induction l with
  | nil => simp [hol,word]
  | cons a l ih =>
    obtain ⟨e,b⟩ := a
    rw [hol,word,map_mul,ih]
    cases b
    · simp only [Bool.false_eq_true,if_false,R.unitary]
      rfl
    rfl

theorem hol_cont [IsTopologicalGroup G] (l : List Step) : Continuous (hol (G := G) l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    refine Continuous.mul ?_ ih
    split_ifs
    · exact continuous_apply _
    exact (continuous_apply _).inv

/-! ## Weighted means of routes -/

variable {Γ : Type} [Fintype Γ]

/-- The weighted sum of the matrices along several routes. -/
def average (p : Γ → ℝ) (l : Γ → List Step) (x : Cell → G) : Matrix N N ℂ :=
  ∑ γ, p γ • R.ρ (hol (l γ) x)

theorem average_cont [IsTopologicalGroup G] (p : Γ → ℝ) (l : Γ → List Step) :
    Continuous (average R p l) :=
  continuous_finsetSum _ fun γ _ => (R.cont.comp (hol_cont (l γ))).const_smul (p γ)

/-- Routes in the time slice 0 between the same sites give an observable with static charges. -/
theorem average_charged [IsTopologicalGroup G] {E : Finset Cell}
    (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) {u v : Axis → ℤ} (hu : u 0 = 0) (hv : v 0 = 0)
    (p : Γ → ℝ) {l : Γ → List Step} (r : ∀ γ, Route u (l γ) v) (s : ∀ γ, ∀ a ∈ l γ, a.1 ∈ E) :
    Charged R E u v (average R p l) where
  cont := average_cont R p l
  base := hE
  start := hu
  stop := hv
  uses x y h := Finset.sum_congr rfl fun γ _ => by rw [hol_congr fun a ha => h _ (s γ a ha)]
  gauge h x := by
    simp only [average,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [(r γ).gauge,map_mul,map_mul,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype Γ] in
/-- The number of common links does not depend on the set in which the links are counted. -/
theorem common_val {E : Finset Cell} (l m : List (E × Bool)) :
    (common (l.map (Prod.map Subtype.val id)) (m.map (Prod.map Subtype.val id))).card =
      (common l m).card := by
  have n (l : List (E × Bool)) : names (l.map (Prod.map Subtype.val id)) =
      (names l).map (Function.Embedding.subtype _) := by
    ext e
    simp [names]
  rw [common,n,n,← Finset.map_inter,Finset.card_map]
  rfl

/-- Letters in E, seen as elements of E. -/
def inside {E : Finset Cell} (l : List Step) (h : ∀ a ∈ l, a.1 ∈ E) : List (E × Bool) :=
  l.pmap (fun a k => (⟨a.1,k⟩,a.2)) h

theorem inside_val {E : Finset Cell} (l : List Step) (h : ∀ a ∈ l, a.1 ∈ E) :
    (inside l h).map (Prod.map Subtype.val id) = l := by
  rw [inside,List.map_pmap]
  simp

theorem inside_nodup {E : Finset Cell} {l : List Step} (h : ∀ a ∈ l, a.1 ∈ E)
    (n : (l.map Prod.fst).Nodup) : ((inside l h).map Prod.fst).Nodup := by
  have e : ((inside l h).map Prod.fst).map Subtype.val = l.map Prod.fst := by
    rw [List.map_map]
    conv_rhs => rw [← inside_val l h,List.map_map]
    rfl
  exact List.Nodup.of_map _ (e ▸ n)

theorem word_inside {E : Finset Cell} (l : List (E × Bool)) (m : Cell → Matrix N N ℂ) :
    word l (fun e => m e) = word (l.map (Prod.map Subtype.val id)) m := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,word,ih]; rfl

end

/-! ## One step on a torus -/

section
variable [Extra]
open Theory.WilsonMidplane Theory.WilsonMirror
variable {L : ℕ} [NeZero L] {H : ℕ} {G N : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Fintype N] [DecidableEq N] [Nonempty N] (R : Colour G N)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {Γ : Type} [Fintype Γ]

omit [Extra] [NeZero L] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem rho_iso {I : Type} (x : I → G) : Iso fun e => R.ρ (x e) := by
  intro e b B
  cases b
  · change ‖(R.ρ (x e))ᴴ * B‖ = ‖B‖
    rw [← R.unitary,norm_left]
  exact norm_left R _ B

section
variable {R}
variable {E : Finset Cell} {u v : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}

omit [Nonempty N] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G]

/-- The square of the difference of an observable at two configurations. -/
def gap (k : Charged R E u v A) : C((Cell → G) × (Cell → G),ℝ) :=
  ⟨fun q => ‖A q.2 - A q.1‖^2,by have := k.cont; fun_prop⟩

theorem gap_gauge (k : Charged R E u v A) (h : (Axis → ℤ) → G) (a b : Cell → G) :
    gap k (regauge h a,regauge h b) = gap k (a,b) := by
  change ‖A (regauge h b) - A (regauge h a)‖^2 = ‖A b - A a‖^2
  rw [k.gauge,k.gauge,← Matrix.sub_mul,← Matrix.mul_sub,norm_right,norm_left]

theorem gap_uses (k : Charged R E u v A) (a a' b b' : Cell → G) (h : ∀ e ∈ E, a e = a' e)
    (h' : ∀ e ∈ E, b e = b' e) : gap k (a,b) = gap k (a',b') := by
  change ‖A b - A a‖^2 = ‖A b' - A a'‖^2
  rw [k.uses _ _ h,k.uses _ _ h']

end

theorem torus_step (hL : L = 2*H) (hH : 1 ≤ H) {β : ℝ} (hb : 0 < β) {E : Finset Cell}
    (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) (inj : Set.InjOn (wrap L) (E : Set Cell))
    {u v : Axis → ℤ} (hu : u 0 = 0) (hv : v 0 = 0) {p : Γ → ℝ} (hp : ∀ γ, 0 ≤ p γ)
    {l : Γ → List Step} (r : ∀ γ, Route u (l γ) v) (s : ∀ γ, ∀ a ∈ l γ, a.1 ∈ E)
    (n : ∀ γ, ((l γ).map Prod.fst).Nodup) :
    ∫ x, ‖average R p l (far (unroll L x)) - average R p l (unroll L x)‖^2 ∂law R ν L β ≤
      Fintype.card N * overlap N (β / Fintype.card N) p l := by
  classical
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b0 : 0 < β / Fintype.card N := div_pos hb n0
  have ch := average_charged R hE hu hv p r s
  obtain ⟨c,w,K,hc,cw,pw,hK,f⟩ := torus_pair R ν hL hH hb.le hE inj
  let Φ (x : Link L → G) : PiLp 2 fun _ : E => Matrix N N ℂ :=
    WithLp.toLp 2 fun e => R.ρ (far (unroll L x) e)
  have cρ := R.cont
  have cu := unroll_cont (G := G) L
  have cf := far_cont (G := G)
  have cΦ : Continuous Φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e => by fun_prop)
  let m (γ : Γ) : List (E × Bool) := inside (l γ) (s γ)
  have value (x : Link L → G) : average R p l (far (unroll L x)) = mix p m (Φ x) := by
    refine Finset.sum_congr rfl fun γ _ => congrArg (p γ • ·) ?_
    rw [hol_word]
    refine Eq.trans ?_ (word_inside (m γ) fun e => R.ρ (far (unroll L x) e)).symm
    rw [inside_val]
  have same : overlap N (β / Fintype.card N) p m = overlap N (β / Fintype.card N) p l := by
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    have a := common_val (m γ) (m δ)
    rw [inside_val,inside_val] at a
    rw [a]
  have main := mix_step (Measure.pi fun _ : Link L => ν) b0 cw pw hK cΦ
    (fun x => rho_iso R fun e : E => far (unroll L x) e) hp (l := m)
    (fun γ => inside_nodup (s γ) (n γ))
  have Q (p : (Link L → G) × (Link L → G)) :
      ∑ e ∈ E, ‖R.ρ (far (unroll L p.1) e) - R.ρ (far (unroll L p.2) e)‖^2 =
        ‖Φ p.1 - Φ p.2‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_coe_sort E]
    rfl
  have ca := ch.cont
  have one := f 1 (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have two := f (gap ch) (gap_gauge ch) (gap_uses ch)
  simp only [Q,ContinuousMap.one_apply,mul_one,integral_const,smul_eq_mul,
    gap,ContinuousMap.coe_mk,value] at one two
  have pl := probability R ν L β
  rw [probReal_univ] at one
  rw [same] at main
  simp only [value]
  rw [two]
  refine (mul_le_mul_of_nonneg_left main hc.le).trans_eq ?_
  rw [mul_left_comm]
  exact (congrArg _ one.symm).trans (mul_one _)

end

/-! ## One step in infinite volume -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  {E : Finset Cell} {u v : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}

/-- The mean square change after n steps in time. -/
def drift (P : Measure (Cell → G)) (A : (Cell → G) → Matrix N N ℂ) (n : ℕ) : ℝ :=
  ∫ x, ‖A (carry n x) - A x‖^2 ∂P

omit [Nonempty N] in
theorem drift_eq (k : Charged R E u v A) (h : Limit R ν β P) (n : ℕ) :
    drift P A n = 2 * (corr P A 0 - corr P A n) := by
  have hp := h.prob
  have ca := k.cont
  have cc := carry_cont (G := G) n
  have sq : ∫ x, ‖A (carry n x)‖^2 ∂P = ∫ x, ‖A x‖^2 ∂P := by
    rw [← mean_real (h.translate (n • unit 0)) (f := fun x => ‖A x‖^2) (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [carry,k.gauge,norm_right,norm_left]
  have i1 : Integrable (fun x => ‖A (carry n x)‖^2) P := cont_int (by fun_prop)
  have i2 : Integrable (fun x => 2 * ⟪A (carry n x),A x⟫_ℝ) P := cont_int (by fun_prop)
  have i3 : Integrable (fun x => ‖A x‖^2) P := cont_int (by fun_prop)
  have i4 : Integrable (fun x => ‖A (carry n x)‖^2 - 2 * ⟪A (carry n x),A x⟫_ℝ) P := i1.sub i2
  simp only [drift,norm_sub_sq_real]
  rw [integral_add i4 i3,integral_sub i1 i2,sq,integral_const_mul]
  simp only [corr,carry_zero,real_inner_self_eq_norm_sq]
  ring

/-- **The one-step bound for a mean of routes**, in every infinite-volume limit. -/
theorem _root_.Theory.WilsonVacuum.Limit.average_step {Γ : Type} [Fintype Γ]
    (h : Limit R ν β P) (hb : 0 < β) (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) (hu : u 0 = 0)
    (hv : v 0 = 0) {p : Γ → ℝ} (hp : ∀ γ, 0 ≤ p γ) {l : Γ → List Step}
    (r : ∀ γ, Route u (l γ) v) (s : ∀ γ, ∀ a ∈ l γ, a.1 ∈ E)
    (n : ∀ γ, ((l γ).map Prod.fst).Nodup) :
    drift P (average R p l) 1 ≤ Fintype.card N * overlap N (β / Fintype.card N) p l := by
  obtain ⟨F,nb,hl,t⟩ := h.tends
  have ca := average_cont R p l
  have cc := carry_cont (G := G) 1
  let f : C(Cell → G,ℝ) :=
    ⟨fun x => ‖average R p l (carry 1 x) - average R p l x‖^2,by fun_prop⟩
  refine le_of_tendsto (t f) ?_
  filter_upwards [(eventually_ge_atTop (E.sup size)).filter_mono hl] with k hk
  rw [torus_integral]
  have q := torus_step R ν (L := 2*k+1+1) (H := k+1) (by ring) (by omega) hb hE (wrap_injOn hk)
    hu hv hp r s n
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) q
  change ‖average R p l (carry 1 (unroll (2*k+1+1) x)) - average R p l (unroll (2*k+1+1) x)‖^2 = _
  rw [far_carry]

end

end
end Theory.WilsonPathStep
