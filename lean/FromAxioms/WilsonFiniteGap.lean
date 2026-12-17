import FromAxioms.WilsonReflection

/-!
# A quantitative gap for a finite Wilson time slice

The vertices and oriented spatial links are arbitrary finite sets. Integrating
the temporal Haar links preserves reflection positivity. For a general strictly
positive kernel, normalized iterates construct a positive eigenfunction. A
comparison of Dirichlet forms then controls every continuous function
orthogonal to it, without requiring an eigenbasis.

For the Wilson kernel, `Colour.finite_gap` gives the factor
1 − exp(−2 β |E|) relative to the top eigenvalue. The spatial weight may
be absorbed in the slice measure. The last two theorems quantify why this
whole-slice estimate alone cannot establish a continuum mass gap.
-/

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {G N E V : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (s t : E → V)

def gauge (v : V → G) (x : E → G) (e : E) := v (s e) * x e * (v (t e))⁻¹

def plaquette (x y : E → G) (v : V → G) (e : E) :=
  x e * (v (t e) * ((y e)⁻¹ * (v (s e))⁻¹))

omit [TopologicalSpace G] in
theorem square_eq (x y : E → G) (v : V → G) (e : E) :
    x e * (gauge s t v y e)⁻¹ = plaquette s t x y v e := by
  simp only [gauge,plaquette,mul_inv_rev,inv_inv]

omit [TopologicalSpace G] in
theorem gauge_comp (u v : V → G) (x : E → G) :
    gauge s t u (gauge s t v x) = gauge s t (u * v) x := by
  ext e
  simp only [gauge,Pi.mul_apply,mul_inv_rev,mul_assoc]

theorem gauge_cont [IsTopologicalGroup G] {X : Type} [TopologicalSpace X]
    {v : X → V → G} {x : X → E → G} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun p => gauge s t (v p) (x p)) := by
  apply continuous_pi
  intro e
  unfold gauge
  fun_prop

namespace Colour

variable (R : Colour G N) [Fintype E]

theorem gauge_invariant (β : ℝ) (x y : E → G) (v : V → G) :
    R.kernel β (gauge s t v x) (gauge s t v y) = R.kernel β x y := by
  have e (i : E) : R.trace (gauge s t v x i * (gauge s t v y i)⁻¹) =
      R.trace (x i * (y i)⁻¹) := by
    rw [← R.invariant (v (s i)) (x i * (y i)⁻¹)]
    congr 1
    unfold gauge
    group
  simp only [kernel,interaction,e]

theorem gauge_shift (β : ℝ) (x y : E → G) (u v : V → G) :
    R.kernel β (gauge s t u x) (gauge s t v y) =
      R.kernel β x (gauge s t (u⁻¹ * v) y) := by
  rw [← R.gauge_invariant s t β x, gauge_comp, mul_inv_cancel_left]

variable [Fintype V] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure (V → G)) [IsProbabilityMeasure ν]

/-- Integrate all temporal links between two consecutive time slices. -/
def transfer (β : ℝ) (x y : E → G) : ℝ :=
  ∫ v, R.kernel β x (gauge s t v y) ∂ν

omit [Fintype V] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [BorelSpace G] [IsProbabilityMeasure ν] in
theorem wilson_action (β : ℝ) (x y : E → G) :
    R.transfer s t ν β x y =
      ∫ v, exp (-β * ∑ i, (1 - R.trace (plaquette s t x y v i))) ∂ν := by
  simp only [transfer,kernel,interaction,square_eq,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one]

omit [Fintype V] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [MeasurableSpace G] in
theorem kernel_pair (β : ℝ) {X : Type} [TopologicalSpace X]
    {x y : X → E → G} (a : Continuous x) (b : Continuous y) :
    Continuous (fun p => R.kernel β (x p) (y p)) := by
  unfold kernel interaction
  apply Continuous.rexp
  apply continuous_const.mul
  apply continuous_const.sub
  apply continuous_finsetSum
  intro e _
  exact R.cont_trace.comp (((continuous_apply e).comp a).mul ((continuous_apply e).comp b).inv)

omit [Fintype V] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [MeasurableSpace G] in
theorem link_cont (β : ℝ) {X : Type} [TopologicalSpace X]
    (x y : X → E → G) (v : X → V → G) (a : Continuous x) (b : Continuous y) (c : Continuous v) :
    Continuous (fun p => R.kernel β (x p) (gauge s t (v p) (y p))) :=
  R.kernel_pair β a (gauge_cont s t c b)

theorem transfer_cont [T2Space G] (β : ℝ) :
    Continuous (fun p : (E → G) × (E → G) => R.transfer s t ν β p.1 p.2) := by
  let f (p : (E → G) × (E → G)) (v : V → G) := R.kernel β p.1 (gauge s t v p.2)
  have a : Continuous f.uncurry :=
    R.link_cont s t β (X := ((E → G) × (E → G)) × (V → G)) (fun p => p.1.1)
      (fun p => p.1.2) Prod.snd continuous_fst.fst continuous_fst.snd continuous_snd
  exact average_cont ν (f := f) a

theorem transfer_bounds [Nonempty N] {β : ℝ} (hb : 0 ≤ β) (x y : E → G) :
    exp (-2 * β * Fintype.card E) ≤ R.transfer s t ν β x y ∧ R.transfer s t ν β x y ≤ 1 := by
  have h : Continuous (fun v => R.kernel β x (gauge s t v y)) :=
    R.link_cont s t β (fun _ => x) (fun _ => y) id continuous_const continuous_const continuous_id
  have i := h.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  unfold transfer
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const _) i (fun v => (R.bounds hb x (gauge s t v y)).1)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono i (integrable_const _) (fun v => (R.bounds hb x (gauge s t v y)).2)

variable [ν.IsMulLeftInvariant]

omit [Fintype V] [CompactSpace G] [SecondCountableTopology G] [IsProbabilityMeasure ν] in
theorem split_link (β : ℝ) (x y : E → G) (u : V → G) :
    (∫ v, R.kernel β (gauge s t u x) (gauge s t v y) ∂ν) = R.transfer s t ν β x y := by
  simp_rw [R.gauge_shift]
  exact integral_mul_left_eq_self (μ := ν) (fun v => R.kernel β x (gauge s t v y)) u⁻¹

end Colour
end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {G N E V : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (s t : E → V)

namespace Colour
variable (R : Colour G N) [Fintype E] [Fintype V] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure (V → G))
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem transfer_symmetric (β : ℝ) (x y : E → G) :
    R.transfer s t ν β x y = R.transfer s t ν β y x := by
  let f (u v : V → G) := R.kernel β (gauge s t u x) (gauge s t v y)
  have h : Continuous f.uncurry :=
    R.kernel_pair β
      (gauge_cont s t (X := (V → G) × (V → G)) (x := fun _ => x)
        (v := Prod.fst) continuous_fst continuous_const)
      (gauge_cont s t (x := fun _ => y) (v := Prod.snd) continuous_snd continuous_const)
  have e := integral_integral_swap_of_hasCompactSupport (μ := ν) (ν := ν)
    (f := f) h (HasCompactSupport.of_compactSpace _)
  have eq (v : V → G) : (∫ u, f u v ∂ν) = R.transfer s t ν β y x := by
    simp_rw [f,R.symmetric β _ (gauge s t v y)]
    exact R.split_link s t ν β y x v
  simp_rw [eq] at e
  simpa only [f,R.split_link,integral_const,probReal_univ,one_smul] using e

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Reflection in the cut through the temporal links. The two copies of the
boundary gauge variable combine into a single Haar link at each vertex. -/
theorem transfer_reflection [T2Space G] [T2Space X] {β : ℝ} (hb : 0 ≤ β) {u : X → E → G} (hu : Continuous u)
    {F : X → ℝ} (hf : Continuous F) :
    0 ≤ ∫ p : X × X, F p.1 * F p.2 * R.transfer s t ν β (u p.1) (u p.2) ∂μ.prod μ := by
  let B (p : X × (V → G)) := gauge s t p.2 (u p.1)
  have b : Continuous B := gauge_cont s t continuous_snd (hu.comp continuous_fst)
  let H (p : (X × (V → G)) × (X × (V → G))) :=
    F p.1.1 * F p.2.1 * R.kernel β (B p.1) (B p.2)
  have h : Continuous H := ((hf.comp continuous_fst.fst).mul
    (hf.comp continuous_snd.fst)).mul (R.kernel_pair β
      (b.comp continuous_fst) (b.comp continuous_snd))
  have a : 0 ≤ ∫ p, H p ∂(μ.prod ν).prod (μ.prod ν) :=
    R.reflection (μ.prod ν) hb b (hf.comp continuous_fst)
  let W (p : X × X) := F p.1 * F p.2 * R.transfer s t ν β (u p.1) (u p.2)
  let J (p : X × X) (v : V → G) := R.kernel β (u p.1) (gauge s t v (u p.2))
  have hj : Continuous J.uncurry :=
    R.link_cont s t β (X := (X × X) × (V → G)) (fun p => u p.1.1) (fun p => u p.1.2)
      Prod.snd (hu.comp continuous_fst.fst) (hu.comp continuous_fst.snd) continuous_snd
  have w : Continuous W := ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul
    (average_cont ν (f := J) hj)
  have inner (p : X × (V → G)) :
      (∫ q, H (p,q) ∂μ.prod ν) = ∫ y, W (p.1,y) ∂μ := by
    have hp : Continuous (fun q => H (p,q)) :=
      h.comp ((continuous_const (y := p)).prodMk continuous_id)
    rw [split ν μ hp]
    simp only [H,B,W,integral_const_mul,R.split_link]
  change 0 ≤ ∫ p, W p ∂μ.prod μ
  rw [split μ μ w]
  rw [split (μ.prod ν) (μ.prod ν) h] at a
  simp_rw [inner] at a
  have c := average_cont μ (f := fun x y => W (x,y)) w
  have j : Continuous (fun p : X × (V → G) => ∫ y, W (p.1,y) ∂μ) := c.comp continuous_fst
  rw [split ν μ j] at a
  simpa only [integral_const,probReal_univ,one_smul] using a

end Colour
end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- A strictly positive transfer kernel on one compact slice. The probability
measure can include a normalized spatial Boltzmann weight. -/
structure Step (X : Type) [TopologicalSpace X] [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  K : X → X → ℝ
  cont : Continuous (Function.uncurry K)
  δ : ℝ
  pos : 0 < δ
  le : δ ≤ 1
  range : ∀ x y, δ ≤ K x y ∧ K x y ≤ 1

attribute [instance] Step.prob

namespace Step
variable (T : Step X)

def act (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => ∫ y, T.K x y * f y ∂T.μ, average_cont T.μ (f := fun x y => T.K x y * f y)
    (T.cont.mul (f.continuous.comp continuous_snd))⟩

def mean (f : C(X,ℝ)) : ℝ := ∫ y, f y ∂T.μ

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem row (x : X) : Continuous (T.K x) :=
  T.cont.comp (continuous_const.prodMk continuous_id)

omit [T2Space X] [SecondCountableTopology X] in
theorem integrable (x : X) (f : C(X,ℝ)) : Integrable (fun y => T.K x y * f y) T.μ :=
  ((T.row x).mul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space X] [SecondCountableTopology X] in
theorem mean_int (f : C(X,ℝ)) : Integrable f T.μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space X] [SecondCountableTopology X] in
theorem mean_pos {g : C(X,ℝ)} (hg : ∀ y, 0 < g y) : 0 < T.mean g := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (hg y).le) (T.mean_int g)).mpr
  have e : Function.support g = Set.univ := Set.eq_univ_of_forall fun y => (hg y).ne'
  rw [e,measure_univ]
  exact one_pos

theorem compare {g : C(X,ℝ)} (hg : ∀ y, 0 < g y) (x : X) :
    T.δ * T.mean g ≤ T.act g x ∧ T.act g x ≤ T.mean g := by
  constructor
  · unfold mean
    rw [← integral_const_mul]
    exact integral_mono ((T.mean_int g).const_mul _) (T.integrable x g)
      (fun y => mul_le_mul_of_nonneg_right (T.range x y).1 (hg y).le)
  exact integral_mono (T.integrable x g) (T.mean_int g)
    (fun y => mul_le_of_le_one_left (hg y).le (T.range x y).2)

theorem act_pos {g : C(X,ℝ)} (hg : ∀ y, 0 < g y) (x : X) : 0 < T.act g x :=
  (mul_pos T.pos (T.mean_pos hg)).trans_le (T.compare hg x).1

theorem rescale (f : C(X,ℝ)) (r : ℝ) (x : X) : T.act (r • f) x = r * T.act f x := by
  simp only [act,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    mul_left_comm (T.K x _) r,integral_const_mul]

theorem lower {f g : C(X,ℝ)} {a : ℝ} (hg : ∀ y, 0 < g y)
    (ha : ∀ y, a * g y ≤ f y) (x : X) :
    (a + T.δ * (T.mean f / T.mean g - a)) * T.act g x ≤ T.act f x := by
  have e : a * T.mean g ≤ T.mean f := by
    unfold mean
    rw [← integral_const_mul]
    exact integral_mono ((T.mean_int g).const_mul _) (T.mean_int f) ha
  have m : 0 ≤ T.mean f / T.mean g - a :=
    sub_nonneg.mpr ((le_div_iff₀ (T.mean_pos hg)).mpr e)
  have u : T.δ * (T.mean f - a * T.mean g) ≤ T.act f x - a * T.act g x := by
    have i := integral_mono
      (((T.mean_int f).sub ((T.mean_int g).const_mul a)).const_mul T.δ)
      ((T.integrable x f).sub ((T.integrable x g).const_mul a))
      (fun y => show T.δ * (f y - a * g y) ≤ T.K x y * f y - a * (T.K x y * g y) by
        rw [mul_left_comm a, ← mul_sub]
        exact mul_le_mul_of_nonneg_right (T.range x y).1 (sub_nonneg.mpr (ha y)))
    simp only [Pi.sub_apply] at i
    rw [integral_const_mul,integral_sub (T.mean_int f) ((T.mean_int g).const_mul a),
      integral_sub (T.integrable x f) ((T.integrable x g).const_mul a),
      integral_const_mul,integral_const_mul] at i
    exact i
  rw [add_mul,add_comm,← le_sub_iff_add_le]
  refine (mul_le_mul_of_nonneg_left (T.compare hg x).2 (mul_nonneg T.pos.le m)).trans ?_
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (T.mean_pos hg).ne']
  exact u

theorem upper {f g : C(X,ℝ)} {b : ℝ} (hg : ∀ y, 0 < g y)
    (hb : ∀ y, f y ≤ b * g y) (x : X) :
    T.act f x ≤ (b + T.δ * (T.mean f / T.mean g - b)) * T.act g x := by
  have h := T.lower (f := -f) (a := -b) hg
    (fun y => by rw [neg_mul,ContinuousMap.neg_apply]; exact neg_le_neg (hb y)) x
  have a : T.mean (-f) = -T.mean f := by simp [mean,integral_neg]
  have c : T.act (-f) x = -T.act f x := by simp [act,integral_neg]
  rw [a,c,neg_div] at h
  linarith only [h]

def evolve (n : ℕ) (f : C(X,ℝ)) := T.act^[n] f

theorem evolve_succ (n : ℕ) (f : C(X,ℝ)) :
    T.evolve (n+1) f = T.act (T.evolve n f) :=
  Function.iterate_succ_apply' _ _ _

theorem evolve_pos {g : C(X,ℝ)} (hg : ∀ x, 0 < g x) (n : ℕ) :
    ∀ x, 0 < T.evolve n g x := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [T.evolve_succ]; exact T.act_pos ih

/-- Only the width of the comparison interval matters. The centre can move. -/
theorem squeeze {f g : C(X,ℝ)} {a b : ℝ} (hg : ∀ y, 0 < g y)
    (ha : ∀ y, a * g y ≤ f y) (hb : ∀ y, f y ≤ b * g y) (n : ℕ) :
    ∃ l r : ℝ, r - l = (1 - T.δ)^n * (b - a) ∧
      (∀ x, l * T.evolve n g x ≤ T.evolve n f x) ∧
      (∀ x, T.evolve n f x ≤ r * T.evolve n g x) := by
  induction n with
  | zero => exact ⟨a,b,by rw [pow_zero,one_mul],ha,hb⟩
  | succ n ih =>
    obtain ⟨l,r,e,u,v⟩ := ih
    rw [pow_succ',mul_assoc,← e]
    simp only [evolve_succ]
    refine ⟨_,_,?_,T.lower (T.evolve_pos hg n) u,T.upper (T.evolve_pos hg n) v⟩
    ring

theorem ratio {f g : C(X,ℝ)} {a b : ℝ} (hg : ∀ y, 0 < g y)
    (ha : ∀ y, a * g y ≤ f y) (hb : ∀ y, f y ≤ b * g y) (n : ℕ) (x y : X) :
    |T.evolve n f x / T.evolve n g x - T.evolve n f y / T.evolve n g y| ≤
      (1 - T.δ)^n * (b - a) := by
  obtain ⟨l,r,e,u,v⟩ := T.squeeze hg ha hb n
  have low (z) := (le_div_iff₀ (T.evolve_pos hg n z)).mpr (u z)
  have high (z) := (div_le_iff₀ (T.evolve_pos hg n z)).mpr (v z)
  rw [← e,abs_sub_le_iff]
  exact ⟨sub_le_sub (high x) (low y),sub_le_sub (high y) (low x)⟩

def partition (n : ℕ) := T.evolve n 1

theorem partition_pos (n : ℕ) : ∀ x, 0 < T.partition n x :=
  T.evolve_pos (g := 1) (fun _ => one_pos) n

theorem partition_ratio (n : ℕ) (x y : X) :
    T.δ ≤ T.partition n x / T.partition n y := by
  rw [le_div_iff₀ (T.partition_pos n y)]
  cases n with
  | zero => change T.δ * 1 ≤ 1; rw [mul_one]; exact T.le
  | succ n =>
    unfold partition
    rw [T.evolve_succ]
    exact (mul_le_mul_of_nonneg_left (T.compare (T.partition_pos n) y).2 T.pos.le).trans
      (T.compare (T.partition_pos n) x).1

theorem partition_step (n : ℕ) (x : X) :
    T.δ ^ 2 ≤ T.partition (n+1) x / T.partition n x := by
  let g := T.partition n
  have h := (T.compare (T.partition_pos n) x).1
  have b : T.δ * g x ≤ T.mean g := by
    have u : ∀ y, T.δ * g x ≤ g y :=
      fun y => (le_div_iff₀ (T.partition_pos n x)).mp (T.partition_ratio n y x)
    simpa only [mean,integral_const,probReal_univ,one_smul] using
      (integral_mono (integrable_const _) (T.mean_int g) u)
  rw [le_div_iff₀ (T.partition_pos n x)]
  change T.δ ^ 2 * T.evolve n 1 x ≤ T.evolve (n+1) 1 x
  rw [T.evolve_succ]
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left b T.pos.le).trans h

def normalized (z : X) (n : ℕ) : C(X,ℝ) :=
  (T.partition n z)⁻¹ • T.partition n

theorem normalized_apply (z : X) (n : ℕ) (x : X) :
    T.normalized z n x = T.partition n x / T.partition n z := by
  rw [normalized,ContinuousMap.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem normalized_bound (z : X) (n : ℕ) (x : X) :
    T.δ ≤ T.normalized z n x ∧ T.normalized z n x ≤ 1 / T.δ := by
  rw [T.normalized_apply]
  refine ⟨T.partition_ratio n x z,?_⟩
  rw [div_le_div_iff₀ (T.partition_pos n z) T.pos,one_mul,mul_comm]
  exact (le_div_iff₀ (T.partition_pos n x)).mp (T.partition_ratio n z x)

theorem successive (n : ℕ) (x y : X) :
    |T.partition (n+1) x / T.partition n x - T.partition (n+1) y / T.partition n y| ≤
      (1 - T.δ)^n := by
  have h (p : X) : (0 : ℝ) * (1 : C(X,ℝ)) p ≤ T.act 1 p :=
    by rw [zero_mul]; exact (T.partition_pos 1 p).le
  have k (p : X) : T.act 1 p ≤ (1 : ℝ) * (1 : C(X,ℝ)) p := by
    have a := (T.compare (g := 1) (fun _ => one_pos) p).2
    simpa [mean,integral_const] using a
  have e := T.ratio (g := 1) (fun _ => one_pos) h k n x y
  rw [sub_zero,mul_one] at e
  exact e

theorem normalized_dist (z : X) (n : ℕ) :
    dist (T.normalized z n) (T.normalized z (n+1)) ≤ (1/T.δ / T.δ^2) * (1-T.δ)^n := by
  have hd := T.pos
  have hp := sub_nonneg.mpr T.le
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  let r (x : X) := T.partition (n+1) x / T.partition n x
  have rz : 0 < r z := div_pos (T.partition_pos _ _) (T.partition_pos _ _)
  have e : T.normalized z n x - T.normalized z (n+1) x =
      T.normalized z n x / r z * (r z - r x) := by
    rw [T.normalized_apply,T.normalized_apply]
    dsimp only [r]
    have a := T.partition_pos n z
    have b := T.partition_pos n x
    have c := T.partition_pos (n+1) z
    field_simp
  have hn := hd.trans_le (T.normalized_bound z n x).1
  rw [Real.dist_eq,e,abs_mul,abs_of_pos (div_pos hn rz)]
  exact mul_le_mul (div_le_div₀ (by positivity) (T.normalized_bound z n x).2
    (by positivity) (T.partition_step n z)) (T.successive n z x) (abs_nonneg _)
      (by positivity)

/-- Normalized iterates converge uniformly, including for a continuum of link values. -/
theorem limit (z : X) :
    ∃ h : C(X,ℝ), Tendsto (T.normalized z) atTop (𝓝 h) ∧
      ∀ x, T.δ ≤ h x ∧ h x ≤ 1 / T.δ := by
  have hs := cauchySeq_of_le_geometric _ _ (sub_lt_self _ T.pos) (T.normalized_dist z)
  obtain ⟨h,hh⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨h,hh,fun x => ?_⟩
  have t : Tendsto (fun n => T.normalized z n x) atTop (𝓝 (h x)) :=
    (show Continuous (fun f : C(X,ℝ) => f x) by fun_prop).continuousAt.tendsto.comp hh
  exact ⟨ge_of_tendsto t (Eventually.of_forall fun n => (T.normalized_bound z n x).1),
    le_of_tendsto t (Eventually.of_forall fun n => (T.normalized_bound z n x).2)⟩

theorem normalization_eq (z : X) (n : ℕ) (x : X) :
    T.act (T.normalized z n) x =
      T.act (T.normalized z n) z * T.normalized z (n+1) x := by
  rw [T.normalized_apply z (n+1),normalized,T.rescale,T.rescale,mul_assoc]
  have e : T.act (T.partition n) = T.partition (n+1) := (T.evolve_succ n 1).symm
  rw [e,mul_div_cancel₀ _ (T.partition_pos (n+1) z).ne']

theorem normalized_act_tendsto {z : X} {h : C(X,ℝ)}
    (hh : Tendsto (T.normalized z) atTop (𝓝 h)) (x : X) :
    Tendsto (fun n => T.act (T.normalized z n) x) atTop (𝓝 (T.act h x)) := by
  have p (y : X) : Tendsto (fun n => T.normalized z n y) atTop (𝓝 (h y)) :=
    (show Continuous (fun f : C(X,ℝ) => f y) by fun_prop).continuousAt.tendsto.comp hh
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 / T.δ)
    (fun n => (T.integrable x (T.normalized z n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => (p y).const_mul _)
  have k := (T.range x y)
  have a := T.normalized_bound z n y
  have b := T.pos.le.trans a.1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (T.pos.le.trans k.1) b)]
  exact (mul_le_of_le_one_left b k.2).trans a.2

/-- A positive eigenfunction obtained by taking the limit of empty-boundary
partition functions. No spectral data are needed to construct it. -/
theorem perron (z : X) :
    ∃ (r : ℝ) (h : C(X,ℝ)), 0 < r ∧ h z = 1 ∧ (∀ x, T.δ ≤ h x ∧ h x ≤ 1/T.δ) ∧
      ∀ x, T.act h x = r * h x := by
  obtain ⟨h,hh,b⟩ := T.limit z
  have p (x : X) : Tendsto (fun n => T.normalized z n x) atTop (𝓝 (h x)) :=
    (show Continuous (fun f : C(X,ℝ) => f x) by fun_prop).continuousAt.tendsto.comp hh
  have e : h z = 1 := by
    refine tendsto_nhds_unique (p z) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    exact ((T.normalized_apply z n z).trans (div_self (T.partition_pos _ _).ne')).symm
  have q := T.normalized_act_tendsto hh
  refine ⟨T.act h z,h,T.act_pos (fun x => T.pos.trans_le (b x).1) z,e,b,fun x => ?_⟩
  exact tendsto_nhds_unique (q x) (((q z).mul ((p x).comp (tendsto_add_atTop_nat 1))).congr'
    (Eventually.of_forall fun n => (T.normalization_eq z n x).symm))

/-- Isolation of the leading eigenvalue among real eigenfunctions. The first
alternative also characterizes its whole eigenspace. -/
theorem separate {h : C(X,ℝ)} {r : ℝ} (hr : 0 < r) (hh : ∀ x, 0 < h x)
    (he : ∀ x, T.act h x = r * h x) (z : X)
    {f : C(X,ℝ)} {s : ℝ} (hf : ∀ x, T.act f x = s * f x) :
    (∃ c : ℝ, ∀ x, f x = c * h x) ∨ |s| ≤ (1 - T.δ) * r := by
  let u (x : X) := f x / h x
  have c : Continuous u := f.continuous.div h.continuous (fun x => (hh x).ne')
  have ne : (Set.univ : Set X).Nonempty := ⟨z,Set.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn ne c.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn ne c.continuousOn
  have low (x) : u a * h x ≤ f x := (le_div_iff₀ (hh x)).mp (ha (Set.mem_univ x))
  have high (x) : f x ≤ u b * h x := (div_le_iff₀ (hh x)).mp (hb (Set.mem_univ x))
  rcases (show u a ≤ u b from ha (Set.mem_univ b)).eq_or_lt with e|e
  · exact Or.inl ⟨u a,fun x => le_antisymm ((high x).trans_eq (by rw [e])) (low x)⟩
  right
  have v := T.ratio hh low high 1 b a
  have w (x : X) : T.evolve 1 f x / T.evolve 1 h x = (s / r) * u x := by
    change T.act f x / T.act h x = _
    rw [hf,he, mul_div_mul_comm]
  rw [w,w,← mul_sub,abs_mul,abs_div,abs_of_pos hr,abs_of_pos (sub_pos.mpr e),pow_one] at v
  exact (div_le_iff₀ hr).mp (le_of_mul_le_mul_right v (sub_pos.mpr e))

theorem simple {h : C(X,ℝ)} {r : ℝ} (hr : 0 < r) (hh : ∀ x, 0 < h x)
    (he : ∀ x, T.act h x = r * h x) (z : X)
    {f : C(X,ℝ)} (hf : ∀ x, T.act f x = r * f x) :
    ∃ c : ℝ, ∀ x, f x = c * h x := by
  refine (T.separate hr hh he z hf).resolve_right ?_
  rw [abs_of_pos hr]
  exact (mul_lt_of_lt_one_left hr (sub_lt_self _ T.pos)).not_ge

theorem eigen_bound {h : C(X,ℝ)} {r : ℝ} (hr : 0 < r) (hh : ∀ x, 0 < h x)
    (he : ∀ x, T.act h x = r * h x) {f : C(X,ℝ)} {s : ℝ}
    (hf : ∀ x, T.act f x = s * f x) (hn : ∃ x, f x ≠ 0) (hs : s ≠ r) :
    |s| ≤ (1 - T.δ) * r := by
  obtain ⟨x,hx⟩ := hn
  rcases T.separate hr hh he x hf with ⟨c,e⟩|q
  · have a : f = c • h := by ext y; exact e y
    apply False.elim
    apply hs
    apply mul_right_cancel₀ hx
    rw [← hf,a,T.rescale,he,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm]
  exact q

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
/-- In lattice units the energy of any positive subleading eigenvalue
is at least the minorization constant. -/
theorem energy {s r : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : |s| ≤ (1 - T.δ) * r) : T.δ ≤ -Real.log (s/r) := by
  have b := (div_le_iff₀ hr).mpr ((le_abs_self s).trans h)
  linarith only [Real.log_le_sub_one_of_pos (div_pos hs hr), b]

end Step

/-- A symmetric kernel dominates a multiple of the energy for the constant kernel.
The same scalar shift drops out of the pairwise difference on each side. -/
theorem pair_bound {a b k d : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : d ≤ k)
    (x y c : ℝ) :
    0 ≤ (k * (x^2/a * b - x*y) - d * ((x-c*a)^2/a * b - (x-c*a)*(y-c*b))) +
      (k * (y^2/b * a - y*x) - d * ((y-c*b)^2/b * a - (y-c*b)*(x-c*a))) := by
  have e : 0 ≤ (k-d) * (b*x-a*y)^2 / (a*b) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg _)) (mul_pos ha hb).le
  refine e.trans_eq ?_
  field_simp
  ring

omit [T2Space X] in
theorem symmetrize (μ : Measure X) [IsFiniteMeasure μ] (F : X → X → ℝ)
    (hc : Continuous F.uncurry) (hp : ∀ x y, 0 ≤ F x y + F y x) :
    0 ≤ ∫ x, ∫ y, F x y ∂μ ∂μ := by
  have i := hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun p : X × X => F p.2 p.1) (μ.prod μ) := i.swap
  have p := integral_nonneg (μ := μ.prod μ) (f := fun p : X × X => F p.1 p.2 + F p.2 p.1)
    (fun p => hp p.1 p.2)
  have h : Integrable (fun p : X × X => F p.1 p.2) (μ.prod μ) := i
  rw [integral_add h j,integral_prod _ h,integral_prod_symm _ j] at p
  linarith only [p]

namespace Step
variable (T : Step X)

def cost (h f u : C(X,ℝ)) (x y : X) :=
  T.K x y * ((f x)^2 / h x * h y - f x * f y) -
    T.δ * ((u x)^2 / h x * h y - u x * u y)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem cost_cont {h : C(X,ℝ)} (hh : ∀ x, 0 < h x) (f u : C(X,ℝ)) :
    Continuous (T.cost h f u).uncurry := by
  have w : ∀ p : X × X, h p.1 ≠ 0 := fun p => (hh p.1).ne'
  have z : Continuous (fun p : X × X => T.K p.1 p.2) := T.cont
  unfold Function.uncurry cost
  fun_prop (disch := exact w _)

theorem cost_integral (h f u : C(X,ℝ)) (x : X) :
    (∫ y, T.cost h f u x y ∂T.μ) =
      ((f x)^2 / h x * T.act h x - f x * T.act f x) -
        T.δ * ((u x)^2 / h x * T.mean h - u x * T.mean u) := by
  let a := (f x)^2 / h x
  let b := (u x)^2 / h x
  have A := (T.integrable x h).const_mul a
  have B := (T.integrable x f).const_mul (f x)
  have C := (T.mean_int h).const_mul b
  have D := (T.mean_int u).const_mul (u x)
  have i : Integrable (fun y => a * (T.K x y * h y) - f x * (T.K x y * f y)) T.μ :=
    A.sub B
  have j : Integrable (fun y => T.δ * (b * h y - u x * u y)) T.μ := (C.sub D).const_mul _
  have e (y) : T.cost h f u x y =
      (a * (T.K x y * h y) - f x * (T.K x y * f y)) - T.δ * (b * h y - u x * u y) := by
    unfold cost a b
    ring
  simp only [e]
  rw [integral_sub i j,integral_sub A B,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub C D,integral_const_mul,integral_const_mul]
  rfl

theorem dirichlet {h : C(X,ℝ)} {r : ℝ} (hh : ∀ x, 0 < h x)
    (he : ∀ x, T.act h x = r * h x) (f u : C(X,ℝ)) (hu : T.mean u = 0) (x : X) :
    (∫ y, T.cost h f u x y ∂T.μ) ≤
      r * (f x)^2 - f x * T.act f x - T.δ * r * (u x)^2 := by
  have z : r * h x ≤ T.mean h := (he x).symm.trans_le (T.compare hh x).2
  have a : 0 < h x := hh x
  have w (b : ℝ) : b^2 / h x * (r * h x) = r * b^2 := by field_simp
  rw [T.cost_integral,he,hu,mul_zero,sub_zero,w,mul_assoc T.δ,← w (u x)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left z (by positivity)) T.pos.le) _

/-- The entire orthogonal complement of the Perron state obeys the
quadratic form bound, without expanding in a basis of eigenfunctions. -/
theorem poincare (symm : ∀ x y, T.K x y = T.K y x) {h : C(X,ℝ)} {r : ℝ}
    (hr : 0 < r) (hh : ∀ x, 0 < h x) (he : ∀ x, T.act h x = r * h x)
    (f : C(X,ℝ)) (hc : (∫ x, f x * h x ∂T.μ) = 0) :
    (∫ x, f x * T.act f x ∂T.μ) ≤ (1 - T.δ) * r * ∫ x, (f x)^2 ∂T.μ := by
  let c := T.mean f / T.mean h
  let u := f - c • h
  have eu (x) : u x = f x - c * h x := rfl
  have hu : T.mean u = 0 := by
    unfold mean
    simp only [eu]
    rw [integral_sub (T.mean_int f) ((T.mean_int h).const_mul c),integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (T.mean_pos hh).ne').symm
  have a : 0 ≤ ∫ x, ∫ y, T.cost h f u x y ∂T.μ ∂T.μ := by
    refine symmetrize T.μ _ (T.cost_cont hh f u) (fun x y => ?_)
    unfold cost
    rw [symm y x,eu,eu]
    exact pair_bound (hh x) (hh y) (T.range x y).1 (f x) (f y) c
  let A := (1-T.δ) * r
  let B := 2 * T.δ * r * c
  have i : Integrable (fun x => A * (f x)^2) T.μ := ((f.continuous.pow 2).integrable_of_hasCompactSupport (μ := T.μ)
    (HasCompactSupport.of_compactSpace _)).const_mul A
  have j : Integrable (fun x => B * (f x * h x)) T.μ := ((f.continuous.mul h.continuous).integrable_of_hasCompactSupport (μ := T.μ)
    (HasCompactSupport.of_compactSpace _)).const_mul B
  have k : Integrable (fun x => f x * T.act f x) T.μ := (f.continuous.mul (T.act f).continuous).integrable_of_hasCompactSupport (μ := T.μ)
    (HasCompactSupport.of_compactSpace _)
  have m : Integrable (fun x => ∫ y, T.cost h f u x y ∂T.μ) T.μ :=
    (average_cont T.μ (f := T.cost h f u) (T.cost_cont hh f u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have q : Integrable (fun x => A * (f x)^2 + B * (f x * h x)) T.μ := i.add j
  have v : 0 ≤ ∫ x, A * (f x)^2 + B * (f x * h x) - f x * T.act f x ∂T.μ := by
    refine a.trans (integral_mono m (q.sub k) (fun x => (T.dirichlet hh he f u hu x).trans ?_))
    simp only [eu,A,B]
    linarith only [mul_nonneg (mul_pos T.pos hr).le (sq_nonneg (c*h x))]
  rw [integral_sub q k,integral_add i j,integral_const_mul,integral_const_mul,hc,
    mul_zero,add_zero,sub_nonneg] at v
  exact v

end Step
end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

variable {G N E V : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  (s t : E → V)

namespace Colour
variable (R : Colour G N) [Fintype E] [Fintype V] [Nonempty N]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure (V → G)) [IsProbabilityMeasure ν]
  (μ : Measure (E → G)) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0 ≤ β)

/-- Spatial factors may be included in μ, since an overall normalization
of the transfer operator cancels from an energy difference. -/
def slice : Step (E → G) where
  μ := μ
  prob := inferInstance
  K := R.transfer s t ν β
  cont := R.transfer_cont s t ν β
  δ := exp (-2 * β * Fintype.card E)
  pos := exp_pos _
  le := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hb) (Nat.cast_nonneg _))
  range := R.transfer_bounds s t ν hb

variable [ν.IsMulLeftInvariant]

theorem form_nonneg (f : C(E → G,ℝ)) :
    0 ≤ ∫ x, f x * (R.slice s t ν μ hb).act f x ∂μ := by
  have a := R.transfer_reflection s t ν μ hb
    (continuous_id : Continuous (id : (E → G) → E → G)) f.continuous
  let F (p : (E → G) × (E → G)) := f p.1 * f p.2 * R.transfer s t ν β p.1 p.2
  have c : Continuous F :=
    ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)).mul
      (R.transfer_cont s t ν β)
  change 0 ≤ ∫ p, F p ∂μ.prod μ at a
  rw [split μ μ c] at a
  simp only [F,mul_assoc,mul_comm (f _) (R.transfer s t ν β _ _),integral_const_mul] at a
  exact a

/-- Finite spatial slice, arbitrary compact gauge group with a continuous
unitary representation and arbitrary probability law for the spatial links. -/
theorem finite_gap :
    let T := R.slice s t ν μ hb
    ∃ (r : ℝ) (h : C(E → G,ℝ)), 0 < r ∧ (∀ x, 0 < h x) ∧
      (∀ x, T.act h x = r * h x) ∧
      (∀ f : C(E → G,ℝ), (∫ x, f x * h x ∂μ) = 0 →
        0 ≤ (∫ x, f x * T.act f x ∂μ) ∧
        (∫ x, f x * T.act f x ∂μ) ≤
          (1 - exp (-2 * β * Fintype.card E)) * r * ∫ x, (f x)^2 ∂μ) ∧
      (∀ f : C(E → G,ℝ), (∀ x, T.act f x = r * f x) → ∃ c : ℝ, ∀ x, f x = c * h x) := by
  let T := R.slice s t ν μ hb
  obtain ⟨r,h,hr,_,b,he⟩ := T.perron 1
  have hp (x) := T.pos.trans_le (b x).1
  have hy : ∀ x y, T.K x y = T.K y x := R.transfer_symmetric s t ν β
  exact ⟨r,h,hr,hp,he,fun f hf => ⟨R.form_nonneg s t ν μ hb f,
    T.poincare hy hr hp he f hf⟩,fun _ hf => T.simple hr hp he 1 hf⟩

end Colour
end
end FromAxioms.WilsonTransfer

namespace FromAxioms.WilsonTransfer
open Filter Topology MeasureTheory Real Finset
noncomputable section

/-- A bound from the full time slice has a volume dependence.
Here d is the reciprocal lattice spacing and w is β times the number of links. -/
theorem whole_slice_bound {w d : ℝ} (hd : 2 ≤ d) (hw : d ≤ w) :
    0 ≤ -d * log (1 - exp (-2*w)) ∧ -d * log (1 - exp (-2*w)) ≤ 2 / d := by
  have p : 0 < d := by linarith
  have h : d ≤ exp w := by linarith only [add_one_le_exp w,hw]
  have a : exp (-2*w) ≤ 1 / d^2 := by
    rw [neg_mul,exp_neg,two_mul,exp_add,← one_div,sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_self_le_mul_self p.le h)
  let u := exp (-2*w)
  have b : u ≤ 1/2 :=
    a.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have v : 0 < u := exp_pos _
  have c : 0 < 1-u := by linarith
  have lo : log (1-u) ≤ 0 := log_nonpos c.le (by linarith)
  have hi : -log (1-u) ≤ 2*u := by
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr c)).trans ?_
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ c]
    nlinarith only [mul_nonneg v.le (show 0 ≤ 1-2*u by linarith)]
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p.le) lo,?_⟩
  rw [neg_mul,← mul_neg]
  calc
    _ ≤ d * (2 * u) := mul_le_mul_of_nonneg_left hi p.le
    _ ≤ d * (2 * (1 / d^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by norm_num)) p.le
    _ = 2 / d := by field_simp

/-- The strongest energy bound from the preceding global contraction
vanishes on refinement in this regime. This says nothing about the
limit of the actual excitation energies. -/
theorem whole_slice_limit (d edges : ℕ → ℕ) (β : ℕ → ℝ) (hd : StrictMono d)
    (hw : ∀ᶠ n in atTop, (d n : ℝ) ≤ β n * edges n) :
    Tendsto (fun n => -(d n : ℝ) * log (1 - exp (-2 * β n * edges n))) atTop (𝓝 0) := by
  have t : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop
  have b : ∀ᶠ n in atTop, 0 ≤ -(d n : ℝ) * log (1 - exp (-2 * β n * edges n)) ∧
      -(d n : ℝ) * log (1 - exp (-2 * β n * edges n)) ≤ 2 / (d n : ℝ) := by
    filter_upwards [t.eventually (eventually_ge_atTop 2),hw] with n hn he
    rw [mul_assoc (-2 : ℝ)]
    exact whole_slice_bound hn he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop t) (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

end
end FromAxioms.WilsonTransfer
