import FromAxioms.BulkState

/-!
# Exact translations and reflection of the bulk scalar state

The permutations can depend on the cutoff. No continuity or limiting
symmetry is assumed. The full Gibbs weight is invariant because both
the precision matrix and its diagonal counterterm are transported.
-/
namespace FromAxioms.BulkSymmetry
open QuarticLattice BulkState BulkCorrelations GaussianInteriors
open MeasureTheory ProbabilityTheory StableTilt Matrix Finset TorusReflection
open SmearFourth (E Weak)
noncomputable section
variable {n : ℕ} {t : ℝ} (ht : Weak t)

structure Motion where
  p : ∀ n, Equiv.Perm (Site n)
  iso : ∀ n i j, precision n 1 (p n i) (p n j) = precision n 1 i j

def mirror : Motion := ⟨flip,fun _ => isometry 1⟩

def move (v : ∀ n, Site n) : Motion where
  p n := Equiv.addRight (v n)
  iso n i j := by
    let p := Equiv.addRight (v n)
    let b := p.prodCongr (Equiv.refl (Fin 2))
    have a (e : Site n × Fin 2) (k : Site n) :
        QuarticLattice.gradient n (b e) (p k) = QuarticLattice.gradient n e k := by
      have y : neighbor (p e.1) e.2 = p (neighbor e.1 e.2) := by
        simp only [neighbor,p,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add]
        split <;> apply Prod.ext <;> simp [add_right_comm]
      simp only [QuarticLattice.gradient,Matrix.of_apply,show b e = (p e.1,e.2) from rfl,
        y,Equiv.apply_eq_iff_eq]
    change precision n 1 (p i) (p j) = _
    simp only [precision,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,
      Matrix.mul_apply,conjTranspose_apply,star_trivial]
    congr 1
    rw [← Equiv.sum_comp b (fun e => QuarticLattice.gradient n e (p i) *
      QuarticLattice.gradient n e (p j))]
    exact sum_congr rfl fun e _ => by rw [a,a]

namespace Motion
variable (g : Motion)

def turn (x : Space n) : Space n := WithLp.toLp 2 fun i => x (g.p n i)

theorem green (i j : Site n) :
    (precision n 1)⁻¹ (g.p n i) (g.p n j) = (precision n 1)⁻¹ i j := by
  let A := precision n 1
  have e : A.submatrix (g.p n) (g.p n) = A := by ext; exact g.iso _ _ _
  have a : A⁻¹ = A⁻¹.submatrix (g.p n) (g.p n) := by
    apply Matrix.inv_eq_right_inv
    conv_lhs => lhs; rw [← e]
    rw [submatrix_mul_equiv,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (QuarticLattice.positive n zero_lt_one).det_pos.ne'),submatrix_one_equiv]
  exact congrArg (fun M : Matrix (Site n) (Site n) ℝ => M i j) a.symm

theorem law_eq (n : ℕ) : MeasurePreserving g.turn (law n 1) (law n 1) := by
  let X := (grid n 1).field
  let Y := fun i => X (g.p n i)
  have c (i j : Site n) : cov[X i,X j; law n 1] = (precision n 1)⁻¹ i j :=
    covariance_eval_multivariateGaussian (QuarticLattice.positive n zero_lt_one).inv.posSemidef i j
  have h := GaussianInteriors.identical (QuarticLattice.centered n 1) Y X (by
    intro i j; unfold Y; rw [c,c,g.green])
  have f : Continuous (g.turn : Space n → Space n) := by unfold turn; fun_prop
  refine ⟨f.measurable,?_⟩
  let u (x : Site n → ℝ) := WithLp.toLp 2 x
  have m : Measurable u := by unfold u; fun_prop
  have e := congrArg (Measure.map u) h
  rw [Measure.map_map m (bundle Y).measurable,Measure.map_map m (bundle X).measurable,
    show u ∘ bundle X = id from rfl,Measure.map_id] at e
  exact e

theorem action (x : Space n) : (grid n 1).action (g.turn x) = (grid n 1).action x := by
  have c (i : Site n) : Var[(grid n 1).field i; law n 1] = (precision n 1)⁻¹ i i :=
    variance_eval_multivariateGaussian (QuarticLattice.positive n zero_lt_one).inv.posSemidef i
  rw [QuarticGibbs.Grid.action,QuarticGibbs.Grid.action,← Equiv.sum_comp (g.p n)
    (fun i => (grid n 1).w i * (grid n 1).vertex i x)]
  apply sum_congr rfl
  intro i _
  rw [QuarticGibbs.Grid.vertex,QuarticGibbs.Grid.vertex,c,c,g.green]
  rfl

theorem invariant (t : ℝ) {F : Space n → ℝ} (h : Observable (law n 1) F) :
    E t (fun x => F (g.turn x)) = E t F := by
  have c := h.cont
  have b := (grid n 1).stable.cont
  have k := integral_map (μ := law n 1) (g.law_eq n).measurable.aemeasurable
    (show AEStronglyMeasurable (fun x => F x * Real.exp (-t*(grid n 1).action x))
      ((law n 1).map g.turn) by fun_prop)
  rw [(g.law_eq n).map_eq] at k
  simp_rw [g.action] at k
  unfold E mean raw
  rw [k]

def act : algebra ht →ₗ[ℝ] algebra ht where
  toFun F := ⟨fun n x => F.val n (g.turn x),show Good t _ from by
    have f : Good t F.val := F.property
    refine ⟨fun n => ⟨?_,fun k hk => ?_⟩,fun k => ?_⟩
    · have a := (f.obs n).cont
      unfold turn
      fun_prop
    · exact ((f.obs n).lp k hk).comp_measurePreserving (g.law_eq n)
    obtain ⟨B,b⟩ := f.moments k
    exact ⟨B,fun n => (g.invariant t (((f.obs n).pow k).pow 2)).le.trans (b n)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem state_eq (F : algebra ht) : state ht (act ht g F) = state ht F := by
  have e : eval ht (act ht g F) = eval ht F := funext fun n => g.invariant t (obs ht F n)
  have k := tendsto ht (act ht g F)
  rw [e] at k
  exact tendsto_nhds_unique k (tendsto ht F)

theorem mul (F G : algebra ht) : act ht g (F*G) = act ht g F * act ht g G := rfl

theorem pow (F : algebra ht) (k : ℕ) : act ht g (F^k) = act ht g F ^ k := rfl

def pull (f : ∀ n, Site n → ℝ) (n : ℕ) (i : Site n) := f n ((g.p n).symm i)

theorem bound {M : ℝ} {f : ∀ n, Site n → ℝ} (h : ∀ n, Sample M (f n)) (n : ℕ) :
    Sample M (g.pull f n) :=
  ⟨fun i => (h n).pos ((g.p n).symm i),fun i => (h n).cell ((g.p n).symm i),
    (Equiv.sum_comp (g.p n).symm (f n)).le.trans (h n).total⟩

theorem sample {M : ℝ} {f : ∀ n, Site n → ℝ} (h : ∀ n, Sample M (f n)) :
    act ht g (field ht h) = field ht (g.bound h) := by
  apply Subtype.ext
  funext n x
  change (∑ i, f n i * x (g.p n i)) = ∑ i, g.pull f n i * x i
  rw [← Equiv.sum_comp (g.p n) (fun i => g.pull f n i * x i)]
  simp only [pull,Equiv.symm_apply_apply]
end Motion

end
end FromAxioms.BulkSymmetry

/-!
# Positive-time words and their reflected pairing

The test algebra is generated by powers of fields with nonnegative
densities in a bounded forward time interval. Constants are subtracted
before taking the span. Real linear combinations need not have a sign.
-/
namespace FromAxioms.PositiveTime
open QuarticLattice BulkState BulkSymmetry Filter Finset
open QuarticReflection TorusReflection
open QuarticTori (sizes)
open SmearFourth (Weak)
open BulkCorrelations (Sample)
open MirrorState (TestR)
noncomputable section
variable {t : ℝ} (ht : Weak t) {n : ℕ}

def Short (f : ∀ n, Site n → ℝ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in sizes, ∀ i : Site n, f n i ≠ 0 → i.1.val ≤ C*(n+1)

structure Word where
  M : ℝ
  f : ∀ n, Site n → ℝ
  h : ∀ n, Sample M (f n)
  support : Short f
  k : ℕ

def center (A : algebra ht) := A - state ht A • (1 : algebra ht)
def atom (u : Word) := center ht (field ht u.h ^ u.k)

inductive Future : algebra ht → Prop where
  | atom (u : Word) : Future (PositiveTime.atom ht u)
  | add {x y} : Future x → Future y → Future (x+y)
  | scale (c : ℝ) {x} : Future x → Future (c • x)
  | zero : Future 0

def read (f : Site n → ℝ) : TestR n := fun z =>
  (∑ i : Half n, f i.val * z.2 i) + ∑ i : Wall n, f i.val * z.1 i

theorem eval_read {f : Site n → ℝ} (u : ∀ i, f i ≠ 0 → 2*i.1.val < (n+1)*(n+1))
    (x : Space n) : PolynomialComparison.X f x = read f (wall x,plus x) := by
  unfold PolynomialComparison.X
  rw [TorusReflection.partition]
  have h (i : Half n) : f (other i) = 0 := by
    by_contra a
    have k := u _ a
    have b := i.property
    have ne : i.val.1 ≠ 0 := by intro e; simp [e] at b
    change 2*(-i.val.1).val < _ at k
    rw [Fin.val_neg,if_neg ne] at k b
    omega
  simp only [h,zero_mul,sum_const_zero,add_zero]
  rfl

def Reads (x : algebra ht) : Prop :=
  ∀ᶠ n in sizes, ∃ F : TestR n, Measurable F ∧
    ∀ a : Space n, x.val n a = F (wall a,plus a)

theorem reads {x : algebra ht} (h : Future ht x) : Reads ht x := by
  induction h with
  | zero => exact Eventually.of_forall fun _ => ⟨fun _ => 0,measurable_const,fun _ => rfl⟩
  | add _ _ p q =>
    filter_upwards [p,q] with n a b
    obtain ⟨F,v,w⟩ := a
    obtain ⟨G,r,s⟩ := b
    exact ⟨fun z => F z+G z,v.add r,fun x => congrArg₂ (·+·) (w x) (s x)⟩
  | scale c _ p =>
    filter_upwards [p] with n a
    obtain ⟨F,v,w⟩ := a
    exact ⟨fun z => c * F z,measurable_const.mul v,fun x => congrArg (c * ·) (w x)⟩
  | atom u =>
    obtain ⟨C,p⟩ := u.support
    filter_upwards [p,(eventually_ge_atTop (2*C)).filter_mono QuarticTori.large] with m a b
    have k (i : Site m) (e : u.f m i ≠ 0) : 2*i.1.val < (m+1)*(m+1) :=
      (Nat.mul_le_mul_left 2 (a i e)).trans_lt (by
        rw [← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le b) (Nat.succ_pos m))
    let v := state ht (field ht u.h ^ u.k)
    refine ⟨fun z => read (u.f m) z ^ u.k - v,by unfold read; fun_prop,fun x => ?_⟩
    change PolynomialComparison.X (u.f m) x ^ u.k - v*1 = _
    rw [eval_read k,mul_one]

def pairing (x y : algebra ht) := state ht (x * Motion.act ht mirror y)

theorem positive {x : algebra ht} (h : Future ht x) : 0 ≤ pairing ht x x := by
  have q (n : ℕ) : ∃ F : TestR n, Measurable F ∧
      ((∃ G : TestR n, Measurable G ∧ ∀ a, x.val n a = G (wall a,plus a)) →
        ∀ a, x.val n a = F (wall a,plus a)) := by
    by_cases p : ∃ G : TestR n, Measurable G ∧ ∀ a, x.val n a = G (wall a,plus a)
    · obtain ⟨G,k,e⟩ := p; exact ⟨G,k,fun _ => e⟩
    exact ⟨fun _ => 0,measurable_const,fun b => (p b).elim⟩
  choose F a e using q
  apply BulkState.reflection ht _ F a
  filter_upwards [reads ht h] with n hn
  funext z
  change x.val n z * x.val n (mirror.turn z) = _
  have b : wall (mirror.turn z) = wall z := by
    ext1 i
    change z (flip n i.val) = _
    rw [i.property]; rfl
  rw [e n hn,e n hn,b]
  rfl

theorem symm (x y : algebra ht) : pairing ht x y = pairing ht y x := by
  unfold pairing
  rw [← Motion.state_eq ht mirror (x*_),Motion.mul]
  have h : Motion.act ht mirror (Motion.act ht mirror y) = y := by
    apply Subtype.ext
    funext n z
    change y.val n (mirror.turn (mirror.turn z)) = _
    apply congrArg (y.val n)
    ext i
    exact congrArg (fun j => z j) (twice i)
  rw [h,mul_comm]

theorem lin (x y z : algebra ht) (c : ℝ) :
    pairing ht (x + c • y) z = pairing ht x z + c * pairing ht y z := by
  simp only [pairing,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]

theorem cs {x y : algebra ht} (u : Future ht x) (v : Future ht y) :
    pairing ht x y ^ 2 ≤ pairing ht x x * pairing ht y y := by
  have p (c : ℝ) : 0 ≤ pairing ht x x + 2*c*pairing ht x y + c^2*pairing ht y y := by
    have h := positive ht (u.add (v.scale c))
    rw [lin,symm ht x,lin,symm ht y (x+_),lin,symm ht y x] at h
    linarith only [h]
  rcases (positive ht v).eq_or_lt with q|q
  · by_cases k : pairing ht x y = 0
    · rw [k,← q]; simp
    have b := p (-(pairing ht x x + 1)/(2*pairing ht x y))
    rw [← q,mul_zero,add_zero,show 2 * (-(pairing ht x x + 1)/(2*pairing ht x y)) *
      pairing ht x y = -(pairing ht x x+1) by field_simp] at b
    linarith only [b]
  have b := p (-(pairing ht x y)/pairing ht y y)
  field_simp at b
  linarith

end
end FromAxioms.PositiveTime

/-!
# Forward translations in the reflected form

A shift is a whole number of time steps at each cutoff. The number of
steps per physical unit tends to infinity. Working with the actual
integer shifts preserves the semigroup law exactly, even when the
target duration is irrational.
-/
namespace FromAxioms.ForwardShift
open QuarticLattice BulkState BulkSymmetry PositiveTime Filter
open QuarticTori (sizes)
open SmearFourth (Weak)
open BulkCorrelations (Sample Apart)
open scoped Fin.CommRing
noncomputable section
variable {t : ℝ} (ht : Weak t) {n : ℕ}

abbrev Clock := ℕ → ℕ
def tick (v : Clock) : Motion := move (fun n => ((v n : Axis n),0))

def Size (s : ℝ) (v : Clock) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in sizes, v n ≤ C*(n+1) ∧ s ≤ (v n:ℝ)*spacing n

variable {s u : ℝ} {v w : Clock}

theorem Size.plus (h : Size s v) (k : Size u w) : Size (s+u) (v+w) := by
  obtain ⟨C,c⟩ := h
  obtain ⟨D,d⟩ := k
  refine ⟨C+D,?_⟩
  filter_upwards [c,d] with n a b
  rw [Pi.add_apply,Nat.cast_add,add_mul,add_mul]
  exact ⟨Nat.add_le_add a.1 b.1,add_le_add a.2 b.2⟩

def rounded (s : ℝ) (n : ℕ) := ⌈s*((n:ℝ)+1)⌉₊

theorem represents (s : ℝ) : Size s (rounded s) := by
  refine ⟨⌈s⌉₊,Eventually.of_forall fun n => ?_⟩
  unfold rounded spacing
  rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.le_ceil s) (by positivity),Nat.le_ceil _⟩

def T (v : Clock) := Motion.act ht (tick v)

theorem plus (v w : Clock) (x : algebra ht) : T ht (v+w) x = T ht v (T ht w x) := by
  apply Subtype.ext
  funext n a
  change x.val n ((tick (v+w)).turn a) = x.val n ((tick w).turn ((tick v).turn a))
  apply congrArg (x.val n)
  ext i
  change a (i + (((v n+w n : ℕ) : Axis n),0)) = a (i + ((w n : Axis n),0) + ((v n : Axis n),0))
  rw [Nat.cast_add,add_assoc,add_comm ((w n : Axis n), (0 : Axis n))]
  simp

theorem zero (x : algebra ht) : T ht 0 x = x := by
  apply Subtype.ext
  funext n a
  change x.val n ((tick 0).turn a) = _
  apply congrArg (x.val n)
  ext i
  change a (i + (((0:ℕ) : Axis n),0)) = a i
  simp only [Nat.cast_zero,show ((0:Axis n), (0:Axis n)) = (0:Site n) from rfl,add_zero]

theorem reflect (v : Clock) (y : algebra ht) :
    T ht v (Motion.act ht mirror (T ht v y)) = Motion.act ht mirror y := by
  apply Subtype.ext
  funext n a
  change y.val n ((tick v).turn (mirror.turn ((tick v).turn a))) = y.val n (mirror.turn a)
  apply congrArg (y.val n)
  ext i
  change a (TorusReflection.flip n (i + ((v n : Axis n),0)) + ((v n : Axis n),0)) =
    a (TorusReflection.flip n i)
  apply congrArg (fun z => a z)
  ext <;> simp [TorusReflection.flip]

theorem symmetry (v : Clock) (x y : algebra ht) :
    pairing ht (T ht v x) y = pairing ht x (T ht v y) := by
  unfold pairing
  rw [← Motion.state_eq ht (tick v) (x * _),Motion.mul]
  change state ht (T ht v x * _) = state ht (T ht v x * T ht v _)
  rw [reflect]

theorem time (v : Clock) (i : Site n)
    (p : i.1.val + v n < (n+1)*(n+1)) :
    ((tick v).p n i).1.val = i.1.val + v n := by
  change (i.1 + (v n : Axis n)).val = _
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show v n < _ by omega),
    Nat.mod_eq_of_lt p]

theorem short (h : Size s v) (x : Word) : Short ((tick v).pull x.f) := by
  obtain ⟨C,c⟩ := h
  obtain ⟨D,d⟩ := x.support
  refine ⟨D+C,?_⟩
  filter_upwards [c,d,(eventually_ge_atTop (D+C)).filter_mono QuarticTori.large]
    with n a b k
  intro i hi
  let j := ((tick v).p n).symm i
  have t : j.1.val + v n ≤ (D+C)*(n+1) := by
    rw [Nat.add_mul D C]; exact Nat.add_le_add (b j hi) a.1
  have e := time v j (t.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le k) (Nat.succ_pos n)))
  simp only [j,Equiv.apply_symm_apply] at e
  exact e.le.trans t

theorem adjoint (g : Motion) (x : algebra ht) :
    Motion.act ht g (center ht x) = center ht (Motion.act ht g x) := by
  unfold center
  rw [map_sub,map_smul,Motion.state_eq]
  rfl

theorem future (h : Size s v) {x : algebra ht} (p : Future ht x) :
    Future ht (T ht v x) := by
  induction p with
  | zero => rw [map_zero]; exact .zero
  | scale c _ a => rw [map_smul]; exact a.scale c
  | add _ _ a b => rw [map_add]; exact a.add b
  | atom u =>
    unfold T atom
    rw [adjoint,Motion.pow,Motion.sample]
    exact Future.atom ⟨u.M,_,(tick v).bound u.h,short h u,u.k⟩

theorem separated (h : Size s v) (x y : Word) :
    ∀ᶠ n in sizes, Apart s (mirror.pull x.f n) ((tick v).pull y.f n) := by
  obtain ⟨C,c⟩ := x.support
  obtain ⟨D,d⟩ := y.support
  obtain ⟨E,e⟩ := h
  filter_upwards [c,d,e,(eventually_ge_atTop (2*(C+D+E))).filter_mono QuarticTori.large]
    with n a b q k
  intro i j hi hj
  let l := (mirror.p n).symm i
  let r := ((tick v).p n).symm j
  have ai : l.1.val ≤ C*(n+1) := a l hi
  have bj : r.1.val ≤ D*(n+1) := b r hj
  have hu : 2*(r.1.val + v n + l.1.val) < (n+1)*(n+1) := by
    have m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le k) (Nat.succ_pos n)
    change 2*(C+D+E)*(n+1) < (n+1)*(n+1) at m
    rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul] at m
    have := q.1
    omega
  have w := time v r (by omega)
  have h1 : j.1.val = r.1.val + v n := by simpa only [r,Equiv.apply_symm_apply] using w
  have h2 : j.1 - i.1 = j.1 + l.1 := sub_eq_add_neg _ _
  have z : v n ≤ ScaledGreen.steps (j.1-i.1) := by
    rw [h2,ScaledGreen.steps,Fin.val_add,h1,Nat.mod_eq_of_lt (by omega)]
    omega
  exact q.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast z) (MassiveGreen.spacing_pos n).le)

end
end FromAxioms.ForwardShift

/-!
# The scalar transfer bound on centered positive-time words

The estimates for powers pass to their entire real span. A doubling
argument then replaces every test-dependent prefactor with the actual
squared norm of the reflected vector.
-/
namespace FromAxioms.TransferDecay
open QuarticLattice BulkState BulkSymmetry PositiveTime ForwardShift Filter Real
open SmearFourth (Weak)
open BulkCorrelations (Sample)
noncomputable section
variable {t : ℝ} (ht : Weak t) {x y : algebra ht}

def Decays (x y : algebra ht) : Prop :=
  ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → ∀ v : Clock, Size s v →
    |pairing ht x (T ht v y)| ≤ C * exp (-s/16)

theorem swap (h : Decays ht x y) : Decays ht y x := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun s hs v p => ?_⟩
  rw [PositiveTime.symm,symmetry]
  exact h s hs v p

theorem plus {z : algebra ht} (p : Decays ht x z) (q : Decays ht y z) :
    Decays ht (x+y) z := by
  obtain ⟨A,p⟩ := p
  obtain ⟨B,q⟩ := q
  refine ⟨A+B,fun s hs v h => ?_⟩
  unfold pairing
  rw [add_mul,map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (p s hs v h) (q s hs v h))

theorem scale (c : ℝ) (p : Decays ht x y) : Decays ht (c • x) y := by
  obtain ⟨A,p⟩ := p
  refine ⟨|c| * A,fun s hs v h => ?_⟩
  unfold pairing
  rw [smul_mul_assoc,map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p s hs v h) (abs_nonneg _)

theorem zero (x : algebra ht) : Decays ht 0 x :=
  ⟨0,fun _ _ _ _ => by simp [pairing]⟩

theorem centered (x y : algebra ht) :
    state ht (center ht x * center ht y) = state ht (x*y) - state ht x * state ht y := by
  simp only [center,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    map_sub,map_smul,smul_eq_mul,normalized]
  ring

theorem enlarge {M N : ℝ} {n : ℕ} {f : Site n → ℝ} (h : Sample M f) (a : M ≤ N) :
    Sample N f :=
  ⟨h.pos,fun i => (h.cell i).trans (mul_le_mul_of_nonneg_right a (sq_nonneg _)),
    h.total.trans a⟩

theorem atoms (a b : Word) : Decays ht (atom ht a) (atom ht b) := by
  let M := max a.M b.M
  refine ⟨PowerClustering.coeff (M*(M+M)) b.k a.k * M^2 * 110657,fun s hs v p => ?_⟩
  have f (n : ℕ) : Sample M (mirror.pull a.f n) :=
    enlarge (mirror.bound a.h n) (le_max_left _ _)
  have g (n : ℕ) : Sample M ((tick v).pull b.f n) :=
    enlarge ((tick v).bound b.h n) (le_max_right _ _)
  have z := BulkState.cluster ht f g hs (separated p a b) a.k b.k
  rw [PositiveTime.symm]
  unfold pairing T atom
  rw [adjoint,adjoint,Motion.pow,Motion.pow,Motion.sample,Motion.sample,mul_comm,centered]
  exact (abs_of_nonneg z.1).le.trans z.2

theorem words (p : Future ht x) (q : Future ht y) : Decays ht x y := by
  induction p with
  | zero => exact zero ht _
  | scale c _ a => exact scale ht c a
  | add _ _ a b => exact plus ht a b
  | atom a =>
    apply swap
    induction q with
    | zero => exact zero ht _
    | scale c _ u => exact scale ht c u
    | add _ _ u v => exact plus ht u v
    | atom b => exact atoms ht b a

def weighted (x : algebra ht) (s : ℝ) (v : Clock) :=
  pairing ht x (T ht v x) * exp (s/16)

theorem double (p : Future ht x) {s : ℝ} {v : Clock} (h : Size s v) :
    weighted ht x s v ^ 2 ≤ pairing ht x x * weighted ht x (s+s) (v+v) := by
  have q := cs ht p (future ht h p)
  rw [symmetry,← ForwardShift.plus] at q
  unfold weighted
  rw [mul_pow,add_div,exp_add,← sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right q (sq_nonneg _)

theorem bound (p : Future ht x) {s : ℝ} {v : Clock} (hs : 0 < s) (h : Size s v) :
    pairing ht x (T ht v x) ≤ pairing ht x x * exp (-s/16) := by
  obtain ⟨C,c⟩ := words ht p p
  let a := pairing ht x x
  let b := weighted ht x s v
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  change b ≤ a
  by_contra! bad
  have g (k : ℕ) : ∃ u : ℝ, ∃ w : Clock, Size u w ∧ k*s ≤ u ∧ s ≤ u ∧
      b+k*(b-a) ≤ weighted ht x u w := by
    induction k with
    | zero => exact ⟨s,v,h,by simpa using hs.le,le_rfl,by simp [b]⟩
    | succ k ih =>
      obtain ⟨u,w,y,q,r,z⟩ := ih
      have b0 : b ≤ weighted ht x u w :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr bad.le))).trans z
      have a0 : 0 ≤ a := PositiveTime.positive ht p
      have m := double ht p y
      change _ ≤ a * _ at m
      have ap : 0 < a := by
        rcases a0.eq_or_lt with e|e
        · have o := pow_pos ((e.trans_lt bad).trans_le b0) 2
          rw [← e,zero_mul] at m
          exact False.elim (o.not_ge m)
        exact e
      have q0 : 2*weighted ht x u w-a ≤ weighted ht x (u+u) (w+w) := by
        apply le_of_mul_le_mul_left _ ap
        linarith only [sq_nonneg (weighted ht x u w-a),m]
      refine ⟨u+u,w+w,y.plus y,?_,by linarith only [r,hs],?_⟩
      · rw [Nat.cast_succ]; linarith only [q,r]
      rw [Nat.cast_succ]; linarith only [q0,b0,z]
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1/s) ((C-b)/(b-a)))
  obtain ⟨u,w,pw,q,_,z⟩ := g k
  have r := ((div_lt_iff₀ hs).mp (max_lt_iff.mp hk).1).le.trans q
  have l := (le_abs_self _).trans (c u r w pw)
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at l
  change weighted ht x u w ≤ C at l
  linarith only [z,l,(div_lt_iff₀ (sub_pos.mpr bad)).mp (max_lt_iff.mp hk).2]

theorem contraction (p : Future ht x) {s : ℝ} {v : Clock} (hs : 0 < s) (h : Size s v) :
    pairing ht (T ht v x) (T ht v x) ≤ pairing ht x x * exp (-s/16)^2 := by
  rw [symmetry,← ForwardShift.plus]
  refine (bound ht p (add_pos hs hs) (h.plus h)).trans_eq ?_
  rw [neg_add,add_div,exp_add,sq]

end
end FromAxioms.TransferDecay
