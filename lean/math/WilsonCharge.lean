import math.WilsonCurrent
import math.WilsonStrongCoupling

/-!
# Loops with static charges are convex in time

Let A be a matrix function of the spatial links at time 0 which transforms like an open line
from p to q (`Charged`). `carry n x` is the time slice n of x, carried to time 0 along the time
links, and `corr P A n` is the mean of ⟪A(carry n x),A x⟫. For a straight line A this is N times
the mean of the Wilson loop with n links in time.

At every β ≥ 0 and in every infinite-volume limit

  0 ≤ c² corr n + 2 c d corr (n+1) + d² corr (n+2)  for all real c, d and all n

(`Limit.form`). For even n this is reflection positivity in a time slice, for odd n it is
reflection positivity halfway between two slices, where the cut time links carry the charges.
So corr is nonnegative, decreasing, convex and log-convex (`Form`).
-/

set_option autoImplicit false

namespace Theory.WilsonCharge
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonStrongCoupling
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Convex sequences -/

/-- The quadratic form of two neighbouring steps is not negative. -/
def Form (f : ℕ → ℝ) : Prop := ∀ (c d : ℝ) (n : ℕ), 0 ≤ c^2 * f n + 2*c*d * f (n+1) + d^2 * f (n+2)

section
variable {f : ℕ → ℝ}

theorem Form.nonneg (h : Form f) (n : ℕ) : 0 ≤ f n := by simpa using h 1 0 n

theorem Form.convex (h : Form f) (n : ℕ) : 2 * f (n+1) ≤ f n + f (n+2) := by
  linarith only [h 1 (-1) n]

theorem Form.log_convex (h : Form f) (n : ℕ) : f (n+1)^2 ≤ f n * f (n+2) := by
  have a := h.nonneg n
  rcases a.eq_or_lt with z | p
  · by_contra! k
    rw [← z,zero_mul] at k
    have q := h (-(f (n+2) + 1)) (f (n+1)) n
    rw [← z] at q
    nlinarith only [q,k,h.nonneg (n+2)]
  have q := h (f (n+1)) (-f n) n
  have e : f (n+1)^2 * f n + 2*f (n+1)*(-f n) * f (n+1) + (-f n)^2 * f (n+2) =
      f n * (f n * f (n+2) - f (n+1)^2) := by ring
  rw [e] at q
  linarith only [nonneg_of_mul_nonneg_right q p]

/-- Neighbouring roots increase. -/
theorem Form.root_step (h : Form f) (one : f 0 = 1) (k : ℕ) : f k^(k+1) ≤ f (k+1)^k := by
  induction k with
  | zero => simp [one]
  | succ k ih =>
    rcases (h.nonneg (k+1)).eq_or_lt with z | p
    · rw [← z,zero_pow (by omega)]
      exact pow_nonneg (h.nonneg _) _
    have a := pow_le_pow_left₀ (sq_nonneg _) (h.log_convex k) (k+1)
    rw [mul_pow] at a
    have b := a.trans (mul_le_mul_of_nonneg_right ih (pow_nonneg (h.nonneg (k+2)) (k+1)))
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ b) (pow_pos p k)
    ring

theorem Form.roots (h : Form f) (one : f 0 = 1) {a b : ℕ} (l : a ≤ b) : f a^b ≤ f b^a := by
  induction b, l using Nat.le_induction with
  | base => exact le_rfl
  | succ b l ih =>
    rcases Nat.eq_zero_or_pos b with z | p
    · have : a = 0 := by omega
      subst this
      simp [one]
    have q : (f a^(b+1))^b ≤ (f (b+1)^a)^b := by
      calc (f a^(b+1))^b = (f a^b)^(b+1) := by rw [← pow_mul,← pow_mul,mul_comm]
        _ ≤ (f b^a)^(b+1) := pow_le_pow_left₀ (pow_nonneg (h.nonneg a) b) ih (b+1)
        _ = (f b^(b+1))^a := by rw [← pow_mul,← pow_mul,mul_comm]
        _ ≤ (f (b+1)^b)^a := pow_le_pow_left₀ (pow_nonneg (h.nonneg b) _) (h.root_step one b) a
        _ = (f (b+1)^a)^b := by rw [← pow_mul,← pow_mul,mul_comm]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (h.nonneg _) _) (pow_nonneg (h.nonneg _) _)
      p.ne').mp q

/-- n steps of length T lose at most n times the logarithm of one step. -/
theorem Form.power (h : Form f) (one : f 0 = 1) (n T : ℕ) : f T^n ≤ f (n*T) := by
  rcases Nat.eq_zero_or_pos T with z | p
  · subst z
    simp [one]
  rcases Nat.eq_zero_or_pos n with z | q
  · subst z
    simp [one]
  have a := h.roots one (Nat.le_mul_of_pos_left T q)
  rw [pow_mul] at a
  exact (pow_le_pow_iff_left₀ (pow_nonneg (h.nonneg _) _) (h.nonneg _) p.ne').mp a

theorem Form.antitone (h : Form f) {C : ℝ} (b : ∀ n, f n ≤ C) : Antitone f := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_contra! k
  have s (m : ℕ) : f (n+1) - f n ≤ f (n+m+1) - f (n+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := h.convex (n+m)
      rw [show n+(m+1)+1 = n+m+2 by ring,show n+(m+1) = n+m+1 by ring]
      linarith only [ih,a]
  have g (m : ℕ) : m * (f (n+1) - f n) ≤ f (n+m) - f n := by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := s m
      rw [show n+(m+1) = n+m+1 by ring]
      push_cast
      linarith only [ih,a]
  obtain ⟨m,hm⟩ := exists_nat_gt ((C - f n) / (f (n+1) - f n))
  rw [div_lt_iff₀ (sub_pos.mpr k)] at hm
  linarith only [hm,g m,b (n+m)]

/-- The loss after n steps is at most n times the loss after one step. -/
theorem Form.linear (h : Form f) (n : ℕ) : f 0 - f n ≤ n * (f 0 - f 1) := by
  have s (m : ℕ) : f m - f (m+1) ≤ f 0 - f 1 := by
    induction m with
    | zero => simp
    | succ m ih => linarith only [ih,h.convex m]
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith only [ih,s n]

end

/-! ## Time slices carried to time zero -/

section
variable [Extra]
variable {G : Type} [Group G]

/-- The time slice n, carried to time 0 along the time links. -/
def carry (n : ℕ) (x : Cell → G) : Cell → G :=
  regauge (fun v => path 0 v n x) (shift (n • unit 0) x)

theorem carry_apply (n : ℕ) (x : Cell → G) (e : Cell) : carry n x e =
    path 0 e.1 n x * x (e.1 + n • unit 0,e.2) * (path 0 (e.1 + unit e.2) n x)⁻¹ := rfl

theorem carry_zero (x : Cell → G) : carry 0 x = x := by
  funext e
  simp [carry_apply,path]

theorem regauge_regauge (g h : (Axis → ℤ) → G) (x : Cell → G) :
    regauge g (regauge h x) = regauge (fun v => g v * h v) x := by
  funext e
  simp only [regauge_apply]
  group

theorem path_shift (a : Axis) (v b : Axis → ℤ) (n : ℕ) (x : Cell → G) :
    path a v n (shift b x) = path a (v+b) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih,shift,add_right_comm]

theorem path_add (a : Axis) (v : Axis → ℤ) (n m : ℕ) (x : Cell → G) :
    path a v (n+m) x = path a v n x * path a (v + n • unit a) m x := by
  induction m with
  | zero => simp [path]
  | succ m ih =>
    rw [← add_assoc,path,path,ih,mul_assoc,add_smul,add_assoc]

theorem path_one (a : Axis) (v : Axis → ℤ) (x : Cell → G) : path a v 1 x = x (v,a) := by
  simp [path]

theorem path_regauge (a : Axis) (v : Axis → ℤ) (n : ℕ) (h : (Axis → ℤ) → G) (x : Cell → G) :
    path a v n (regauge h x) = h v * path a v n x * (h (v + n • unit a))⁻¹ := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,path,ih,regauge_apply,succ_nsmul,← add_assoc]
    group

/-- First n steps, then m steps. -/
theorem carry_add (n m : ℕ) (x : Cell → G) : carry (n+m) x =
    regauge (fun v => path 0 v n x) (carry m (shift (n • unit 0) x)) := by
  funext e
  rw [regauge_apply,carry_apply,carry_apply,path_add,path_add,path_shift,path_shift,shift,
    add_smul,add_right_comm e.1 (m • unit 0),add_assoc e.1]
  group

theorem far_carry (x : Cell → G) : WilsonCurrent.far x = carry 1 x := by
  funext e
  rw [WilsonCurrent.far_apply,carry_apply,path_one,path_one,one_smul]

theorem nat_tick (n : ℕ) : (n • unit 0 : Axis → ℤ) = Pi.single 0 (n:ℤ) := by
  funext a
  by_cases h : a = 0
  · subst h; simp [unit]
  simp [unit,h]

theorem tick_self (n : ℕ) : (n • unit 0 : Axis → ℤ) 0 = n := by rw [nat_tick,Pi.single_eq_same]

theorem tick_ne (n : ℕ) {a : Axis} (h : a ≠ 0) : (n • unit 0 : Axis → ℤ) a = 0 := by
  rw [nat_tick,Pi.single_eq_of_ne h]

/-- A time path in the reflected picture of a later slice runs backwards. -/
theorem path_mirror {v : Axis → ℤ} (hv : v 0 = 0) (x : Cell → G) (k m : ℕ) :
    path 0 v k (reflect (shift ((k+m) • unit 0) x)) = (path 0 (v + m • unit 0) k x)⁻¹ := by
  induction k generalizing m with
  | zero => simp [path]
  | succ k ih =>
    have e : WilsonVacuum.flip (v + k • unit 0,(0:Axis)) =
        (v + Pi.single 0 (-(k:ℤ)-1),(0:Axis)) := by
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases h : a = 0
      · subst h
        simp only [WilsonVacuum.flip,Function.update_self,Pi.add_apply,tick_self,hv,ite_true,
          Pi.single_eq_same]
        ring
      simp only [WilsonVacuum.flip,Function.update_of_ne h,Pi.add_apply,tick_ne k h,
        Pi.single_eq_of_ne h]
    have t : v + Pi.single 0 (-(k:ℤ)-1) + (k+1+m) • unit 0 = v + m • unit 0 := by
      rw [nat_tick,nat_tick,add_assoc,← Pi.single_add]
      congr 2
      push_cast
      ring
    rw [path,show k+1+m = k+(m+1) by ring,ih,← show k+1+m = k+(m+1) by ring]
    change _ * (if (0:Axis) = 0 then (shift _ x (WilsonVacuum.flip (v + k • unit 0,0)))⁻¹
      else _) = _
    rw [ite_eq_left rfl,e]
    change _ * (x (v + Pi.single 0 (-(k:ℤ)-1) + (k+1+m) • unit 0,0))⁻¹ = _
    rw [t,← mul_inv_rev,add_comm k 1,path_add,path_one,one_smul,add_smul,one_smul,
      add_assoc v]

/-- The slice of time 0, seen from time n in the reflected picture. -/
theorem carry_mirror (n : ℕ) (x : Cell → G) {e : Cell} (h0 : e.1 0 = 0) (h : e.2 ≠ 0) :
    regauge (fun v => path 0 v n x) (carry n (reflect (shift (n • unit 0) x))) e = x e := by
  have h1 : (e.1 + unit e.2) 0 = 0 := by
    simp [unit,h0,h.symm]
  have f : WilsonVacuum.flip (e.1 + n • unit 0,e.2) = (e.1 + Pi.single 0 (-(n:ℤ)),e.2) := by
    refine Prod.ext (funext fun a => ?_) rfl
    by_cases k : a = 0
    · subst k
      simp only [WilsonVacuum.flip,Function.update_self,Pi.add_apply,tick_self,h0,ite_eq_right h,
        Pi.single_eq_same,zero_add]
    simp only [WilsonVacuum.flip,Function.update_of_ne k,Pi.add_apply,tick_ne n k,
      Pi.single_eq_of_ne k]
  have t : e.1 + Pi.single 0 (-(n:ℤ)) + n • unit 0 = e.1 := by
    rw [nat_tick,add_assoc,← Pi.single_add]
    simp
  have a := path_mirror h0 x n 0
  have b := path_mirror h1 x n 0
  simp only [add_zero,zero_smul] at a b
  rw [regauge_apply,carry_apply,a,b]
  change _ * (_ * (if e.2 = 0 then _ else
    shift _ x (WilsonVacuum.flip (e.1 + n • unit 0,e.2))) * _) * _ = _
  rw [ite_eq_right h,f]
  change _ * (_ * x (e.1 + Pi.single 0 (-(n:ℤ)) + n • unit 0,e.2) * _) * _ = _
  rw [t]
  group

/-! ## The links which are read -/

/-- The links read by the slice n over the links E. -/
def reach (E : Finset Cell) (n : ℕ) : Finset Cell :=
  E.image (fun e => (e.1 + n • unit 0,e.2)) ∪ E.biUnion fun e => (Finset.range n).biUnion fun k =>
    {(e.1 + k • unit 0,(0:Axis)),(e.1 + unit e.2 + k • unit 0,(0:Axis))}

theorem path_local {a : Axis} {v : Axis → ℤ} {n : ℕ} {x y : Cell → G}
    (h : ∀ k < n, x (v + k • unit a,a) = y (v + k • unit a,a)) : path a v n x = path a v n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path,path,ih fun k hk => h k (hk.trans n.lt_succ_self),h n n.lt_succ_self]

theorem carry_local {E : Finset Cell} {n : ℕ} {x y : Cell → G}
    (h : ∀ i ∈ reach E n, x i = y i) {e : Cell} (he : e ∈ E) : carry n x e = carry n y e := by
  have a : path 0 e.1 n x = path 0 e.1 n y := path_local fun k hk => h _ <|
    Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_range.mpr hk,by simp⟩⟩
  have b : path 0 (e.1 + unit e.2) n x = path 0 (e.1 + unit e.2) n y :=
    path_local fun k hk => h _ <|
      Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr
        ⟨k,Finset.mem_range.mpr hk,by simp⟩⟩
  rw [carry_apply,carry_apply,a,b,h (e.1 + n • unit 0,e.2)
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩))]

theorem reach_time {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) {n : ℕ} {i : Cell}
    (hi : i ∈ reach E n) : 0 ≤ i.1 0 ∧ i.1 0 ≤ n ∧ (i.2 = 0 → i.1 0 < n) := by
  rw [reach,Finset.mem_union,Finset.mem_image,Finset.mem_biUnion] at hi
  rcases hi with ⟨e,he,rfl⟩ | ⟨e,he,hi⟩
  · obtain ⟨a,b⟩ := hE e he
    simp only [Pi.add_apply,tick_self,a]
    exact ⟨by omega,by omega,fun z => absurd z b⟩
  obtain ⟨a,b⟩ := hE e he
  rw [Finset.mem_biUnion] at hi
  obtain ⟨k,hk,hi⟩ := hi
  have hk' := Finset.mem_range.mp hk
  have u : unit e.2 0 = 0 := by simp [unit,b.symm]
  rw [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · simp only [Pi.add_apply,tick_self,a]
    exact ⟨by omega,by omega,fun _ => by omega⟩
  simp only [Pi.add_apply,tick_self,a,u]
  exact ⟨by omega,by omega,fun _ => by omega⟩

end

/-! ## Observables with charges at their ends -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype N] [DecidableEq N]

/-- A continuous matrix function of the spatial links E at time 0 which transforms like the
holonomy of a line from p to q. -/
structure Charged (R : Colour G N) (E : Finset Cell) (p q : Axis → ℤ)
    (A : (Cell → G) → Matrix N N ℂ) : Prop where
  cont : Continuous A
  base : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0
  start : p 0 = 0
  stop : q 0 = 0
  uses : ∀ x y : Cell → G, (∀ e ∈ E, x e = y e) → A x = A y
  gauge : ∀ h x, A (regauge h x) = R.ρ (h p) * A x * R.ρ (h q)⁻¹

theorem carry_cont (n : ℕ) : Continuous (carry (G := G) n) := by
  refine continuous_pi fun e => ?_
  simp only [carry_apply]
  exact ((path_cont _ _ _).mul (continuous_apply _)).mul (path_cont _ _ _).inv

omit [Extra] [IsTopologicalGroup G] in
theorem inner_frame (R : Colour G N) (g h : G) (A B : Matrix N N ℂ) :
    ⟪R.ρ g * A * R.ρ h⁻¹,R.ρ g * B * R.ρ h⁻¹⟫_ℝ = ⟪A,B⟫_ℝ := by
  rw [inner_mul_right,← R.unitary,Matrix.mul_assoc (R.ρ g * B),← map_mul,inv_inv,
    inv_mul_cancel,map_one,Matrix.mul_one,inner_mul_left,← Matrix.mul_assoc,star_mul_self,
    Matrix.one_mul]

variable {R : Colour G N} {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}

omit [IsTopologicalGroup G] in
theorem Charged.pair (c : Charged R E p q A) (h : (Axis → ℤ) → G) (x y : Cell → G) :
    ⟪A (regauge h x),A (regauge h y)⟫_ℝ = ⟪A x,A y⟫_ℝ := by
  rw [c.gauge,c.gauge,inner_frame]

omit [IsTopologicalGroup G] in
/-- The charged pairing of two slices only depends on their distance. -/
theorem Charged.slide (c : Charged R E p q A) (s u : ℕ) (x : Cell → G) :
    ⟪A (carry u (shift (s • unit 0) x)),A (carry s (reflect (shift (s • unit 0) x)))⟫_ℝ =
      ⟪A (carry (s+u) x),A x⟫_ℝ := by
  rw [← c.pair (fun v => path 0 v s x),← carry_add,
    c.uses _ x fun e he => carry_mirror s x (c.base e he).1 (c.base e he).2]

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

/-- The mean of an observable at time n with itself at time 0, with static charges between. -/
def corr (P : Measure (Cell → G)) (A : (Cell → G) → Matrix N N ℂ) (n : ℕ) : ℝ :=
  ∫ x, ⟪A (carry n x),A x⟫_ℝ ∂P

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem mean_real {m : (Cell → G) → Cell → G} (h : MeasurePreserving m P P) {f : (Cell → G) → ℝ}
    (hf : Continuous f) : ∫ x, f (m x) ∂P = ∫ x, f x ∂P := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]

theorem Charged.pairing (c : Charged R E p q A) (h : Limit R ν β P) (s u : ℕ) :
    ∫ x, ⟪A (carry u x),A (carry s (reflect x))⟫_ℝ ∂P = corr P A (s+u) := by
  have cu := carry_cont (G := G) u
  have cs := carry_cont (G := G) s
  have cr := reflect_cont (G := G)
  have ca := c.cont
  rw [← mean_real (h.translate (s • unit 0)) (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall (c.slide s u))

/-- Two neighbouring slices with real coefficients. -/
def blend (A : (Cell → G) → Matrix N N ℂ) (c d : ℝ) (s : ℕ) (x : Cell → G) : Matrix N N ℂ :=
  c • A (carry s x) + d • A (carry (s+1) x)

omit [Fintype N] [DecidableEq N] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem blend_cont (h : Continuous A) (c d : ℝ) (s : ℕ) : Continuous (blend A c d s) :=
  ((h.comp (carry_cont s)).const_smul c).add ((h.comp (carry_cont (s+1))).const_smul d)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [TopologicalSpace G] in
theorem four {a b c d : (Cell → G) → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (hd : Integrable d P) : ∫ x, (a x + b x + (c x + d x)) ∂P =
      ∫ x, a x ∂P + ∫ x, b x ∂P + (∫ x, c x ∂P + ∫ x, d x ∂P) := by
  have h : Integrable (fun x => a x + b x) P := ha.add hb
  have k : Integrable (fun x => c x + d x) P := hc.add hd
  rw [integral_add h k,integral_add ha hb,integral_add hc hd]

theorem Charged.expand (k : Charged R E p q A) (h : Limit R ν β P) (c d : ℝ) (s u : ℕ) :
    ∫ x, ⟪blend A c d u x,blend A c d s (reflect x)⟫_ℝ ∂P =
      c^2 * corr P A (s+u) + 2*c*d * corr P A (s+u+1) + d^2 * corr P A (s+u+2) := by
  have hp := h.prob
  have cr := reflect_cont (G := G)
  have cc := carry_cont (G := G)
  have ca := k.cont
  have i (a b : ℕ) : Integrable (fun x => ⟪A (carry a x),A (carry b (reflect x))⟫_ℝ) P :=
    cont_int (by have := cc a; have := cc b; fun_prop)
  have e (x : Cell → G) : ⟪blend A c d u x,blend A c d s (reflect x)⟫_ℝ =
      c^2 * ⟪A (carry u x),A (carry s (reflect x))⟫_ℝ +
        c*d * ⟪A (carry u x),A (carry (s+1) (reflect x))⟫_ℝ +
        (c*d * ⟪A (carry (u+1) x),A (carry s (reflect x))⟫_ℝ +
        d^2 * ⟪A (carry (u+1) x),A (carry (s+1) (reflect x))⟫_ℝ) := by
    simp only [blend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [e]
  rw [four ((i _ _).const_mul _) ((i _ _).const_mul _) ((i _ _).const_mul _)
    ((i _ _).const_mul _)]
  simp only [integral_const_mul,k.pairing h]
  rw [show s+1+u = s+u+1 by ring,show s+(u+1) = s+u+1 by ring,show s+1+(u+1) = s+u+2 by ring]
  ring

/-- Reflection in a time slice. -/
theorem Charged.even (k : Charged R E p q A) (h : Limit R ν β P) (c d : ℝ) (s : ℕ) :
    0 ≤ ∫ x, ⟪blend A c d s x,blend A c d s (reflect x)⟫_ℝ ∂P := by
  have hp := h.prob
  have cr := reflect_cont (G := G)
  have cb := blend_cont k.cont c d s
  let b := stdOrthonormalBasis ℝ (Matrix N N ℂ)
  have e (x : Cell → G) : ⟪blend A c d s x,blend A c d s (reflect x)⟫_ℝ =
      ∑ i, ⟪blend A c d s (reflect x),b i⟫_ℝ * ⟪blend A c d s x,b i⟫_ℝ := by
    rw [real_inner_comm,← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (blend A c d s x)]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => cont_int (by fun_prop)]
  refine Finset.sum_nonneg fun i _ => ?_
  refine h.reflective.positive (reach E s ∪ reach E (s+1))
    ⟨fun x => ⟪blend A c d s x,b i⟫_ℝ,by fun_prop⟩ (fun e he => ?_) fun x y l => ?_
  · rcases Finset.mem_union.mp he with a | a <;> exact (reach_time k.base a).1
  change ⟪c • A (carry s x) + d • A (carry (s+1) x),b i⟫_ℝ =
    ⟪c • A (carry s y) + d • A (carry (s+1) y),b i⟫_ℝ
  rw [k.uses (carry s x) (carry s y) fun e he =>
      carry_local (fun j hj => l j (Finset.mem_union_left _ hj)) he,
    k.uses (carry (s+1) x) (carry (s+1) y) fun e he =>
      carry_local (fun j hj => l j (Finset.mem_union_right _ hj)) he]

end

/-! ## Reflection between two slices -/

section
variable [Extra]
open Theory.WilsonMidplane Theory.WilsonMirror WilsonResampling
variable {L : ℕ} [NeZero L] {H : ℕ} {G N : Type} [Group G]

omit [NeZero L] in
/-- A link of the slices over E, one step later, lies on the upper side. -/
theorem reach_upper {E : Finset Cell} (hE : ∀ e ∈ E, e.1 0 = 0 ∧ e.2 ≠ 0) (hL : L = 2*H)
    {k : ℕ} (hk : k < H) {i : Cell} (hi : i ∈ reach E k) : Upper H (wrap L (i.1 + unit 0,i.2)) := by
  obtain ⟨a,b,c⟩ := reach_time hE hi
  obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le a
  have v : height (wrap L (i.1 + unit 0,i.2)).1 = t+1 := by
    change (((i.1 + unit 0) 0 : ℤ) : ZMod L).val = t+1
    have z : (i.1 + unit 0) 0 = ((t+1 : ℕ) : ℤ) := by simp [unit,ht]
    rw [z,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]
  unfold Upper
  rw [v]
  refine ⟨by omega,?_⟩
  split_ifs with z
  · have := c z
    omega
  omega

variable [TopologicalSpace G] [IsTopologicalGroup G] [Fintype N] [DecidableEq N]
  {R : Colour G N} {E : Finset Cell} {p q : Axis → ℤ} {A : (Cell → G) → Matrix N N ℂ}

omit [IsTopologicalGroup G] in
/-- The slices after the cut, in the glued configuration. -/
theorem Charged.after (k : Charged R E p q A) (hL : L = 2*H) {s : ℕ} (hs : s < H)
    (x y : Link L → G) : A (carry (s+1) (unroll L (glue H x (midway y)))) =
      R.ρ ((unroll L y (p,0))⁻¹) * A (carry (s+1) (unroll L x)) * R.ρ ((unroll L y (q,0))⁻¹)⁻¹ := by
  have z {v : Axis → ℤ} (hv : v 0 = 0) : unroll L (glue H x (midway y)) (v,0) =
      (unroll L y (v,0))⁻¹ * unroll L x (v,0) := by
    have s0 : height (wrapSite L v) = 0 := by simp [height,wrapSite,hv]
    have f : back (wrapSite L v) = wrapSite L v := fixed_site hL _ (Or.inl s0) apart
    change glue H x (midway y) (wrapSite L v,0) =
      (y (wrapSite L v,0))⁻¹ * x (wrapSite L v,0)
    rw [glue_time,ite_eq_left s0,midway_time,f]
  have l : A (carry s (shift (1 • unit 0) (unroll L (glue H x (midway y))))) =
      A (carry s (shift (1 • unit 0) (unroll L x))) :=
    k.uses _ _ fun e he => carry_local (fun i hi => by
      rw [one_smul]
      exact glue_upper x (midway y) (reach_upper k.base hL hs hi)) he
  rw [add_comm s 1,carry_add,carry_add,k.gauge,k.gauge,l,path_one,path_one,path_one,path_one,
    z k.start,z k.stop]
  simp only [map_mul,mul_inv_rev,Matrix.mul_assoc]

omit [IsTopologicalGroup G] in
/-- The slices before the cut, in the glued configuration. -/
theorem Charged.before (k : Charged R E p q A) (hL : L = 2*H) {s : ℕ} (hs : s < H)
    (x y : Link L → G) : A (carry s (reflect (unroll L (glue H x (midway y))))) =
      R.ρ ((unroll L y (p,0))⁻¹) * A (carry (s+1) (unroll L y)) * R.ρ ((unroll L y (q,0))⁻¹)⁻¹ := by
  have m : reflect (unroll L (glue H x (midway y))) =
      shift (1 • unit 0) (unroll L (midway (glue H x (midway y)))) := by
    have w : wrapSite L (unit 0) = side L 0 := by
      have a := wrap_add L (0 : Axis → ℤ) 0
      rw [zero_add] at a
      rw [a]
      funext i
      simp [wrapSite]
    rw [← unroll_mirror,← midway_mirror,one_smul,shift_unroll,w]
  have l : A (carry s (shift (1 • unit 0) (unroll L (midway (glue H x (midway y)))))) =
      A (carry s (shift (1 • unit 0) (unroll L y))) :=
    k.uses _ _ fun e he => carry_local (fun i hi => by
      rw [one_smul]
      exact glue_midway hL x y (reach_upper k.base hL hs hi)) he
  rw [m,l,add_comm s 1,carry_add,k.gauge,path_one,path_one]
  simp only [← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
  rw [Matrix.mul_assoc,← map_mul]
  simp

variable [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [Nonempty N] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)}

omit [Extra] [T2Space G] [Nonempty N] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The kernel of the cut plaquettes is positive on vector functions. -/
theorem vector_reflection {X I F : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] [Fintype I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hb : 0 ≤ β)
    {u : X → I → G} (hu : Continuous u) {Φ : X → F} (hΦ : Continuous Φ) {g : X → ℝ}
    (hg : Continuous g) : 0 ≤ ∫ p : X × X, g p.1 * g p.2 * R.kernel β (u p.1) (u p.2) *
      ⟪Φ p.1,Φ p.2⟫_ℝ ∂μ.prod μ := by
  let b := stdOrthonormalBasis ℝ F
  let f (i) (x : X) : ℝ := ⟪Φ x,b i⟫_ℝ * g x
  have cf (i) : Continuous (f i) := (hΦ.inner continuous_const).mul hg
  have kc : Continuous fun p : X × X => R.kernel β (u p.1) (u p.2) := by
    have a : Continuous fun p : X × X => R.interaction (u p.1) (u p.2) := (R.gram hu).cont
    unfold Colour.kernel
    exact (continuous_const.mul (continuous_const.sub a)).rexp
  have t (i) : 0 ≤ ∫ p : X × X, f i p.1 * f i p.2 * R.kernel β (u p.1) (u p.2) ∂μ.prod μ :=
    R.reflection μ hb hu (cf i)
  refine (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => t i).trans_eq ?_
  have j (i) : Integrable (fun p : X × X => f i p.1 * f i p.2 * R.kernel β (u p.1) (u p.2))
      (μ.prod μ) := WilsonGaussian.compact_int μ
    ((((cf i).comp continuous_fst).mul ((cf i).comp continuous_snd)).mul kc)
  rw [← integral_finsetSum _ fun i _ => j i]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← b.sum_inner_mul_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (Φ p.2)]
  simp only [f]
  ring

variable (R ν) in
/-- An observable which is a pairing of the two halves of the glued lattice has a nonnegative
mean. -/
theorem glued (hL : L = 2*H) (hb : 0 ≤ β) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Φ : (Link L → G) → F} (hΦ : Continuous Φ)
    (O : C(Link L → G,ℝ)) (o : ∀ x y, O (glue H x (midway y)) = ⟪Φ x,Φ y⟫_ℝ) :
    0 ≤ ∫ x, O x ∂law R ν L β := by
  let μ := Measure.pi fun _ : Link L => ν
  let D := density (energy (L := L) R β)
  have hd : ∀ x, 0 < D x := density_pos _
  have a : ∫ x, O x ∂tilt μ D = mean μ D O := integral_tilt μ D hd O
  rw [law_eq,a]
  refine div_nonneg ?_ (partition_pos μ D hd).le
  have g : MeasurePreserving (fun p : (Link L → G) × (Link L → G) => glue H p.1 (midway p.2))
      (μ.prod μ) μ := (glue_prior ν H).comp ((MeasurePreserving.id μ).prod (midway_prior ν))
  have i := integral_map (μ := μ.prod μ) g.measurable.aemeasurable
    (f := fun x => (D*O) x) (D*O).continuous.aestronglyMeasurable
  rw [g.map_eq] at i
  rw [i]
  refine (vector_reflection (R := R) μ hb (wing_cont H) hΦ
    (cost_cont R H β).neg.rexp).trans_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))
  change _ = density (energy R β) (glue H p.1 (midway p.2)) * O (glue H p.1 (midway p.2))
  rw [o,glue_weight R hL]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] in
theorem Charged.halves (k : Charged R E p q A) (hL : L = 2*H) (c d : ℝ) {s : ℕ} (hs : s+1 < H)
    (x y : Link L → G) : ⟪blend A c d (s+1) (unroll L (glue H x (midway y))),
      blend A c d s (reflect (unroll L (glue H x (midway y))))⟫_ℝ =
        ⟪blend A c d (s+1) (unroll L x),blend A c d (s+1) (unroll L y)⟫_ℝ := by
  have f (B C : Matrix N N ℂ) (g h : G) : c • (R.ρ g * B * R.ρ h⁻¹) + d • (R.ρ g * C * R.ρ h⁻¹) =
      R.ρ g * (c • B + d • C) * R.ρ h⁻¹ := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  unfold blend
  rw [k.after hL (by omega),k.after hL hs,k.before hL (by omega),k.before hL hs,f,f,inner_frame]

variable (ν) in
theorem Charged.torus_odd (k : Charged R E p q A) (hL : L = 2*H) (hb : 0 ≤ β) (c d : ℝ) {s : ℕ}
    (hs : s+1 < H) : 0 ≤ ∫ x, ⟪blend A c d (s+1) (unroll L x),
      blend A c d s (reflect (unroll L x))⟫_ℝ ∂law R ν L β := by
  have cu := unroll_cont (G := G) L
  have c0 := (blend_cont k.cont c d s).comp ((reflect_cont (G := G)).comp cu)
  have c1 := (blend_cont k.cont c d (s+1)).comp cu
  exact glued R ν hL hb c1 ⟨_,c1.inner c0⟩ (k.halves hL c d hs)

/-- Reflection halfway between two slices. -/
theorem Charged.odd (k : Charged R E p q A) (h : Limit R ν β P) (hb : 0 ≤ β) (c d : ℝ) (s : ℕ) :
    0 ≤ ∫ x, ⟪blend A c d (s+1) x,blend A c d s (reflect x)⟫_ℝ ∂P := by
  obtain ⟨l,nb,hl,t⟩ := h.tends
  have cr := reflect_cont (G := G)
  have cb0 := blend_cont k.cont c d s
  have cb1 := blend_cont k.cont c d (s+1)
  let F : C(Cell → G,ℝ) := ⟨fun x => ⟪blend A c d (s+1) x,blend A c d s (reflect x)⟫_ℝ,by fun_prop⟩
  refine ge_of_tendsto (t F) ?_
  filter_upwards [(eventually_ge_atTop (s+1)).filter_mono hl] with n hn
  rw [torus_integral]
  exact k.torus_odd ν (L := 2*n+1+1) (H := n+1) (by omega) hb c d (by omega)

/-- **Reflection positivity for open lines with static charges.** -/
theorem Charged.form (k : Charged R E p q A) (h : Limit R ν β P) (hb : 0 ≤ β) :
    Form (corr P A) := by
  intro c d n
  rcases Nat.even_or_odd' n with ⟨s,rfl | rfl⟩
  · have a := k.even h c d s
    rw [k.expand h,← two_mul] at a
    exact a
  have a := k.odd h hb c d s
  rw [k.expand h,← add_assoc,← two_mul] at a
  exact a

end

end
end Theory.WilsonCharge
