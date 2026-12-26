import math.WilsonMoments

/-!
# Time-reflected correlations on a line and in finite volumes

Reflection turns a pair of positive-time translations into their sum.
Positivity of real linear combinations of two differences gives
convexity inequalities for the correlations and squared increments.
Decay on a cofinal set of times controls every earlier increment.

In a periodic box the same inequalities hold only over a finite
segment. A strict increase after rescaling forces exponential growth
up to the end of all sufficiently large segments. This permits both
the separation and the number of tests to grow with the volume,
using only convergence at each fixed separation.

A second argument uses both endpoints of a finite segment. It bounds
the reflected squared increments by an inverse square and controls
the sum weighted by distance, without a gap hypothesis.
-/

set_option autoImplicit false

namespace Theory.WilsonHankel
open Real Set Filter Topology WilsonMoments
noncomputable section

section
/-- A reflection inequality for a word and its translate. -/
def ConvexSteps (Q : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 2*Q (s+t) ≤ Q s + Q (s+2*t)

variable {Q : ℝ → ℝ}

theorem ConvexSteps.uniform (q : ConvexSteps Q)
    (c : ContinuousOn Q (Icc 0 1)) (b : BddAbove (range fun n : ℕ => Q n)) :
    BddAbove (Q '' Ici 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
  obtain ⟨B,hB⟩ := b
  refine ⟨(C+B)/2,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change 0 ≤ x at hx
  let n := ⌊2*x⌋₊
  let y := 2*x - n
  have p : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have m : y ≤ 1 := by
    have l : 2*x < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    unfold y
    linarith
  have a := hC (mem_image_of_mem Q (show y ∈ Icc (0:ℝ) 1 from ⟨p,m⟩))
  have j : Q n ≤ B := hB (mem_range_self n)
  have l : y + n = 2*x := sub_add_cancel _ _
  rcases le_total y (n:ℝ) with d|d
  · have z := q y (x-y) p (by linarith)
    rw [show y+(x-y) = x by ring,show y+2*(x-y) = n by linarith] at z
    linarith
  · have z := q n (x-n) (by positivity) (by linarith)
    rw [show (n:ℝ)+(x-n) = x by ring,show (n:ℝ)+2*(x-n) = y by linarith] at z
    linarith

theorem ConvexSteps.decreasing (q : ConvexSteps Q) (b : BddAbove (Q '' Ici 0)) :
    AntitoneOn Q (Ici 0) := by
  obtain ⟨B,hB⟩ := b
  intro x hx y _ h
  change 0 ≤ x at hx
  by_contra! e
  let v := y-x
  have hv : 0 ≤ v := sub_nonneg.mpr h
  have inc (n : ℕ) : Q y - Q x ≤ Q (x+(n+1:ℕ)*v) - Q (x+n*v) := by
    induction n with
    | zero => simp [v,add_sub_cancel]
    | succ n ih =>
      have r := q (x+n*v) v (by positivity) hv
      rw [show x+n*v+v = x+(n+1:ℕ)*v by push_cast; ring,
        show x+n*v+2*v = x+(n+1+1:ℕ)*v by push_cast; ring] at r
      linarith
  have lower (n : ℕ) : Q x + n*(Q y-Q x) ≤ Q (x+n*v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have j := inc n
      rw [Nat.cast_succ] at j ⊢
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-Q x)/(Q y-Q x))
  have a : Q (x+n*v) ≤ B := hB (mem_image_of_mem Q (mem_Ici.mpr (by positivity)))
  linarith only [(div_lt_iff₀ (sub_pos.mpr e)).mp hn,a,lower n]

end

section
/-- Evaluation on a word minus twice its translate. -/
def filtered (Q : ℝ → ℝ) (h t : ℝ) := Q t - 4*Q (t+h) + 4*Q (t+2*h)

def series (Q : ℝ → ℝ) (h : ℝ) (n : ℕ) := Q (n*h)

variable {Q : ℝ → ℝ} {h : ℝ}

theorem filtered_bounded (b : BddAbove (Q '' Ici 0)) (u : ∀ t, 0 ≤ t → 0 ≤ Q t)
    (hh : 0 ≤ h) : BddAbove (filtered Q h '' Ici 0) := by
  obtain ⟨B,hB⟩ := b
  refine ⟨5*B,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change 0 ≤ x at hx
  have a : Q x ≤ B := hB (mem_image_of_mem Q hx)
  have c : Q (x+2*h) ≤ B := hB (mem_image_of_mem Q (mem_Ici.mpr (by positivity)))
  unfold filtered
  linarith [u (x+h) (by positivity)]

theorem drop_law (hh : 0 ≤ h) (q : ConvexSteps Q) (r : ConvexSteps (filtered Q h))
    (b : BddAbove (Q '' Ici 0)) (u : ∀ t, 0 ≤ t → 0 ≤ Q t) :
    DropLaw (series Q h) := by
  constructor
  · intro n
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    exact q.decreasing b (mem_Ici.mpr (by positivity : (0:ℝ) ≤ n*h))
      (mem_Ici.mpr (by positivity)) (mul_le_mul_of_nonneg_right (by push_cast; linarith) hh)
  apply monotone_nat_of_le_succ
  intro n
  have k := r.decreasing (filtered_bounded b u hh)
    (mem_Ici.mpr (by positivity : (0:ℝ) ≤ n*h))
    (mem_Ici.mpr (by positivity : (0:ℝ) ≤ n*h+h)) (by linarith)
  have a := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2^n by positivity)
  dsimp only [filtered,scaled,series] at a ⊢
  rw [show (n:ℝ)*h+h+h = n*h+2*h by ring] at a
  simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
  rw [show (n:ℝ)*h+h+h = n*h+2*h by ring,show (n:ℝ)*h+2*h+h = n*h+h+2*h by ring]
  linarith only [a]

end

section
variable {Q : ℝ → ℝ} {h : ℝ}

theorem drop_bound {s : ℕ → ℝ} (d : DropLaw s) (e : Halves s) (i j : ℕ) :
    s (4*i) - s (4*i+j) ≤ j * ((s 0-s 1) * (1/16:ℝ)^i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := d.halves_iff_antitone.mp e (show 0 ≤ 4*i+j by omega)
    have k := d.1 (4*i+j)
    have c : (2:ℝ)^(4*i) * (s (4*i+j) - s (4*i+j+1)) ≤ s 0 - s 1 := by
      simp only [scaled,pow_zero,one_mul] at a k
      refine le_trans ?_ a
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
        (nonneg_of_mul_nonneg_right k (by positivity))
    rw [pow_mul,show (2:ℝ)^4 = 16 by norm_num] at c
    have q : s (4*i+j)-s (4*i+j+1) ≤ (s 0-s 1)*(1/16:ℝ)^i := by
      rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact c
    rw [Nat.cast_succ,Nat.add_succ]
    linarith

theorem second_difference (hh : 0 ≤ h) (l : AntitoneOn Q (Ici 0))
    (d : DropLaw (series Q h)) (e : Halves (series Q h))
    (i : ℕ) {r t : ℝ} (hr : (4*i:ℕ)*h ≤ r) (hrt : r ≤ t) (ht : t ≤ (4*i+4:ℕ)*h) :
    Q r - 2*Q ((r+t)/2) + Q t ≤ (4*(Q 0-Q h))*(1/16:ℝ)^i := by
  have a := drop_bound d e i 4
  simp only [series,Nat.cast_zero,zero_mul,Nat.cast_one,one_mul] at a
  have pr : 0 ≤ r := le_trans (by positivity) hr
  have l₁ := l (mem_Ici.mpr (by positivity)) (mem_Ici.mpr pr) hr
  have l₂ := l (mem_Ici.mpr (by linarith : 0 ≤ (r+t)/2))
    (mem_Ici.mpr (by linarith : 0 ≤ t)) (by linarith)
  have l₃ := l (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by positivity)) ht
  norm_num only [Nat.cast_ofNat] at a
  linarith only [a,l₁,l₂,l₃]

end

section
/-- A mixed inner product of two differences. Only the real part is
needed in the applications to complex observables. -/
def cross {Y : Type*} (K : Y → Y → ℝ) (x y z w : Y) :=
  K x z - K x w - (K y z - K y w)

def quadratic (a U V W Z : ℝ) := U - a * W - a * V + a^2 * Z

def test {Y : Type*} (K : Y → Y → ℝ) (a : ℝ) (x y z w : Y) :=
  quadratic a (cross K x y x y) (cross K x y z w) (cross K z w x y) (cross K z w z w)

structure PositiveOn {Y : Type*} (K : Y → Y → ℝ) (D : Set Y) : Prop where
  diagonal : ∀ x ∈ D, 0 ≤ K x x
  combinations : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, ∀ a, 0 ≤ test K a x y z w

theorem quadratic_bound {C U V Z : ℝ} (hc : 0 < C)
    (t : 0 ≤ quadratic C U V V Z) (h : U ≤ C*V) : V ≤ C*Z := by
  unfold quadratic at t
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem quadratic_limit {C U V Z : ℝ} (hc : 0 < C)
    {f g k : ℕ → ℝ} (hu : Tendsto f atTop (𝓝 U)) (hv : Tendsto g atTop (𝓝 V))
    (hw : Tendsto k atTop (𝓝 V)) (h : U ≤ C*V)
    (p : ∀ᶠ n in atTop, 0 ≤ quadratic C (f n) (g n) (k n) Z) :
    V ≤ C*Z := by
  refine quadratic_bound hc ?_ h
  exact ge_of_tendsto
    (((hu.sub (tendsto_const_nhds.mul hw)).sub (tendsto_const_nhds.mul hv)).add
      tendsto_const_nhds) p

variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

/-- Reflection in the origin turns two rightward shifts into the sum
of the shifts. -/
structure Path (K : Y → Y → ℝ) (D : Set Y) (Q : ℝ → ℝ) (f : ℝ → Y) : Prop where
  inside : ∀ t, 0 ≤ t → f t ∈ D
  pair : ∀ s t, 0 ≤ s → 0 ≤ t → K (f s) (f t) = Q (s+t)

theorem Path.nonneg (b : Path K D Q f) (p : PositiveOn K D) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ Q s := by
  have d : 0 ≤ s/2 := by positivity
  have a := p.diagonal _ (b.inside _ d)
  rwa [b.pair _ _ d d,add_halves] at a

end

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

theorem Path.convex (b : Path K D Q f) (p : PositiveOn K D) : ConvexSteps Q := by
  intro s t hs ht
  have d : 0 ≤ s/2 := by positivity
  have e : 0 ≤ s/2+t := by positivity
  have a := p.combinations _ (b.inside _ d) _ (b.inside _ e)
    _ (b.inside _ d) _ (b.inside _ e) 0
  simp only [test,quadratic,cross,zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    b.pair _ _ d d,b.pair _ _ d e,b.pair _ _ e d,b.pair _ _ e e] at a
  rw [add_halves,show s/2+(s/2+t) = s+t by ring,show s/2+t+s/2 = s+t by ring,
    show s/2+t+(s/2+t) = s+2*t by ring] at a
  linarith

theorem Path.filtered_convex (b : Path K D Q f) (p : PositiveOn K D)
    {h : ℝ} (hh : 0 ≤ h) : ConvexSteps (filtered Q h) := by
  intro s t hs ht
  have d : 0 ≤ s/2 := by positivity
  have e : 0 ≤ s/2+t := by positivity
  have j : 0 ≤ s/2+h := by positivity
  have k : 0 ≤ s/2+t+h := by positivity
  have a := p.combinations _ (b.inside _ d) _ (b.inside _ e)
    _ (b.inside _ j) _ (b.inside _ k) 2
  simp only [test,quadratic,cross,b.pair _ _ d d,b.pair _ _ d e,b.pair _ _ d j,b.pair _ _ d k,
    b.pair _ _ e d,b.pair _ _ e e,b.pair _ _ e j,b.pair _ _ e k,
    b.pair _ _ j d,b.pair _ _ j e,b.pair _ _ j j,b.pair _ _ j k,
    b.pair _ _ k d,b.pair _ _ k e,b.pair _ _ k j,b.pair _ _ k k] at a
  unfold filtered
  ring_nf at a ⊢
  linarith only [a]

end

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

theorem Path.oscillation (b : Path K D Q f) (p : PositiveOn K D)
    (c : ContinuousOn Q (Icc 0 1)) (q : BddAbove (range fun n : ℕ => Q n))
    {h : ℝ} (hh : 0 ≤ h) (e : Halves (series Q h)) (i : ℕ)
    {r t : ℝ} (hr : (4*i:ℕ)*h ≤ 2*r) (hrt : r ≤ t) (ht : 2*t ≤ (4*i+4:ℕ)*h) :
    cross K (f t) (f r) (f t) (f r) ≤ 4*(Q 0-Q h)*(1/16:ℝ)^i := by
  have a := Path.convex b p
  have u := ConvexSteps.uniform a c q
  have d := drop_law hh a (Path.filtered_convex b p hh) u (Path.nonneg b p)
  have k := second_difference hh (ConvexSteps.decreasing a u) d e i hr (by linarith) ht
  have l : 0 ≤ r := by linarith [show (0:ℝ) ≤ (4*i:ℕ)*h by positivity]
  have m := l.trans hrt
  rw [show (2*r+2*t)/2 = r+t by ring, two_mul r,two_mul t] at k
  rw [cross,b.pair t t m m,b.pair t r m l,b.pair r t l m,b.pair r r l l,add_comm t r]
  linarith

end

/-- A nonnegative limiting second-order test does not require a strict
inequality at every finite cutoff. -/
def lateTests {X : Type*} (l : Filter X) (f : ℕ → X → ℝ) :=
  ∃ᶠ n in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ x in l,
    2 * (f (n+1) x - f (n+2) x) ≤ f n x - f (n+1) x + ε

theorem late_iff {X : Type*} {l : Filter X} [l.NeBot] {f : ℕ → X → ℝ} {q : ℕ → ℝ}
    (t : ∀ n, Tendsto (f n) l (𝓝 (q n))) :
    lateTests l f ↔ Halves q := by
  have a (n : ℕ) : Tendsto (fun x => 2 * (f (n+1) x - f (n+2) x) - (f n x - f (n+1) x))
      l (𝓝 (2 * (q (n+1) - q (n+2)) - (q n - q (n+1)))) :=
    (tendsto_const_nhds.mul ((t (n+1)).sub (t (n+2)))).sub ((t n).sub (t (n+1)))
  constructor
  · intro h
    refine Frequently.mono h ?_
    intro n hn
    by_contra! b
    have v := sub_pos.mpr b
    have e := le_of_tendsto_of_frequently (a n) ((hn _ (half_pos v)).mono
      (fun x hx => sub_le_iff_le_add'.mpr hx))
    linarith
  · intro h
    refine Frequently.mono h ?_
    intro n hn ε hε
    have r := (a n).eventually (gt_mem_nhds (show
      2 * (q (n+1) - q (n+2)) - (q n - q (n+1)) < ε by linarith))
    exact (r.mono fun x hx => by linarith).frequently

section
/-- A discrete convex sequence bounded above on even a sparse
cofinal set cannot increase at any step. -/
theorem convex_sparse {s : ℕ → ℝ} {A : ℝ}
    (v : ∀ n, 2*s (n+1) ≤ s n + s (n+2)) (b : ∃ᶠ i in atTop, s (2*i) ≤ A) :
    Antitone s := by
  have j : Monotone (fun n => s (n+1) - s n) := by
    apply monotone_nat_of_le_succ
    intro n
    linarith [v n]
  apply antitone_nat_of_succ_le
  intro n
  by_contra! p
  let δ := s (n+1) - s n
  have pp : 0 < δ := sub_pos.mpr p
  have e (k : ℕ) : s n + k*δ ≤ s (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d : δ ≤ s (n+k+1)-s (n+k) := j (Nat.le_add_right n k)
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((A - s n) / δ)
  obtain ⟨i,hi,bi⟩ := frequently_atTop.mp b (n+m)
  have l : (m:ℝ) ≤ ((2*i-n:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*i-n by omega)
  have h := e (2*i-n)
  rw [Nat.add_sub_of_le (by omega : n ≤ 2*i)] at h
  linarith only [(div_lt_iff₀ pp).mp hm,mul_le_mul_of_nonneg_right l pp.le,h,bi]

variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

def stride (K : Y → Y → ℝ) (f : ℝ → Y) (r h : ℝ) :=
  cross K (f (r+h)) (f r) (f (r+h)) (f r)

def sparse (K : Y → Y → ℝ) (f : ℝ → Y) (h : ℝ) :=
  ∃ A : ℝ, ∃ᶠ i : ℕ in atTop, stride K f (h*i) h ≤ A * (1/16:ℝ)^i

theorem Path.stride_eq (b : Path K D Q f) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    stride K f r h = Q (2*r+2*h) - 2*Q (2*r+h) + Q (2*r) := by
  have a : 0 ≤ r+h := add_nonneg hr hh
  simp only [stride,cross,b.pair _ _ hr hr,b.pair _ _ hr a,b.pair _ _ a hr,b.pair _ _ a a]
  ring

end

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

theorem Path.stride_convex (b : Path K D Q f) (p : PositiveOn K D)
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    8 * stride K f (r+h/2) h ≤ stride K f r h + 16 * stride K f (r+h) h := by
  have a : 0 ≤ r+h := by positivity
  have c : 0 ≤ r+h+h := by positivity
  have e := p.combinations _ (b.inside _ a) _ (b.inside _ hr)
    _ (b.inside _ c) _ (b.inside _ a) 4
  simp only [test,cross,quadratic,b.pair _ _ hr hr,b.pair _ _ hr a,b.pair _ _ hr c,
    b.pair _ _ a hr,b.pair _ _ a a,b.pair _ _ a c,b.pair _ _ c hr,b.pair _ _ c a,
    b.pair _ _ c c] at e
  rw [b.stride_eq (by positivity) hh,b.stride_eq hr hh,b.stride_eq a hh]
  ring_nf at e ⊢
  linarith only [e]

theorem Path.stride_bound (b : Path K D Q f) (p : PositiveOn K D)
    {h : ℝ} (hh : 0 ≤ h) (a : sparse K f h) (i : ℕ) :
    stride K f (h*i) h ≤ stride K f 0 h * (1/16:ℝ)^i := by
  let s := fun n : ℕ => 4^n * stride K f (h*n/2) h
  have step (n : ℕ) : 2*s (n+1) ≤ s n + s (n+2) := by
    have e := b.stride_convex p (show 0 ≤ h*n/2 by positivity) hh
    have c := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 4^n by positivity)
    simp only [s,pow_succ,Nat.cast_succ]
    rw [show h*((n:ℝ)+1)/2 = h*n/2+h/2 by ring,
      show h*((n:ℝ)+1+1)/2 = h*n/2+h by ring]
    linarith only [c]
  have even (j : ℕ) : s (2*j) = (16:ℝ)^j * stride K f (h*j) h := by
    unfold s
    rw [pow_mul,show (4:ℝ)^2 = 16 by norm_num,Nat.cast_mul,Nat.cast_ofNat,
      show h*(2*j)/2 = h*j by ring]
  obtain ⟨A,hA⟩ := a
  have sp : ∃ᶠ j in atTop, s (2*j) ≤ A := by
    refine Frequently.mono hA ?_
    intro j k
    rw [even]
    rwa [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm] at k
  have v := convex_sparse step sp (show 0 ≤ 2*i by omega)
  rw [even,show s 0 = stride K f 0 h by simp [s]] at v
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact v

end

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

theorem Path.stride_positive (b : Path K D Q f) (p : PositiveOn K D)
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    0 ≤ stride K f r h := by
  rw [b.stride_eq hr hh]
  linarith only [b.convex p (2*r) h (by positivity) hh]

end

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

theorem ConvexSteps.scaled_step (a : ConvexSteps Q) {x u : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (j : ℕ) :
    Q (x+u) - Q x ≤ Q (x+j*u+u) - Q (x+j*u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have q := a (x+j*u) u (by positivity) hu
    rw [Nat.cast_succ,show x+((j:ℝ)+1)*u = x+j*u+u by ring,
      show x+j*u+u+u = x+j*u+2*u by ring]
    linarith only [ih,q]

theorem Path.stride_mono (b : Path K D Q f) (p : PositiveOn K D)
    {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    Monotone fun j : ℕ => stride K f r (j*u) := by
  apply monotone_nat_of_le_succ
  intro j
  have l := b.convex p
  have a := l.scaled_step (show 0 ≤ 2*r+j*u by positivity) hu j
  have c := l (2*r+2*(j*u)) u (by positivity) hu
  simp only [b.stride_eq hr (show 0 ≤ (j:ℝ)*u by positivity),
    b.stride_eq hr (show 0 ≤ (↑(j+1:ℕ):ℝ)*u by positivity)]
  simp only [Nat.cast_succ]
  ring_nf at a c ⊢
  linarith only [a,c]

theorem Path.sparse_bound (b : Path K D Q f) (p : PositiveOn K D)
    {h : ℝ} (hh : 0 ≤ h) (a : sparse K f h)
    (i j m : ℕ) (hm : 0 < m) (hj : j ≤ m) :
    stride K f (h*i) (j*(h/m)) ≤ stride K f 0 h * (1/16:ℝ)^i := by
  have z := b.stride_mono p (show 0 ≤ h*i by positivity) (show 0 ≤ h/m by positivity) hj
  dsimp only at z
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at z
  exact z.trans (b.stride_bound p hh a i)

end

/-- Propagation only uses the part of the Hankel matrix inside a box. -/
def Segment (s : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ i, i+2 ≤ m → ∀ a : ℝ, 2*a*s (i+1) ≤ a^2*s i + s (i+2)

theorem Segment.growth {s : ℕ → ℝ} {m n : ℕ} (h : Segment s m)
    {q : ℝ} (hq : 0 < q) (base : q*s n ≤ s (n+1)) :
    ∀ i, n+1 ≤ i → i ≤ m → s (n+1)*q^(i-(n+1)) ≤ s i := by
  have inc (i : ℕ) (hi : n ≤ i) : i+1 ≤ m → q*s i ≤ s (i+1) := by
    induction i,hi using Nat.le_induction with
    | base => exact fun _ => base
    | succ i _ ih =>
      intro hi
      linarith only [h i hi q,mul_le_mul_of_nonneg_left (ih (by omega)) hq.le]
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    intro t
    rw [Nat.succ_sub hi,pow_succ,mul_comm _ q,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hq.le).trans (inc _ (by omega) t)

theorem Segment.scale {s : ℕ → ℝ} {m : ℕ} (h : Segment s m) :
    Segment (fun i => 16^i * s i) m := by
  intro i hi a
  have u := mul_le_mul_of_nonneg_left (h i hi (a/16)) (show (0:ℝ) ≤ 256*16^i by positivity)
  simp only [pow_succ]
  linarith only [u]

/-- A fixed strict increase in the limiting sequence forces
uniform exponential growth up to the end of every sufficiently
large finite segment. There is no rate-of-convergence assumption. -/
theorem matrix_dichotomy {ι : Type*} {l : Filter ι} {s : ℕ → ℝ}
    {M : ι → ℕ} {f : ι → ℕ → ℝ}
    (p : ∀ i, 0 ≤ s i) (v : ∀ i, Tendsto (fun x => f x i) l (𝓝 (s i)))
    (b : ∀ᶠ x in l, Segment (f x) (M x)) :
    Antitone s ∨ ∃ (q A : ℝ) (n : ℕ), 1 < q ∧ 0 < A ∧
      ∀ᶠ x in l, ∀ i, n ≤ i → i ≤ M x → A*q^i ≤ f x i := by
  by_cases e : ∀ i, s (i+1) ≤ s i
  · exact Or.inl (antitone_nat_of_succ_le e)
  push Not at e
  obtain ⟨n,hn⟩ := e
  obtain ⟨q,hq,q0⟩ := exists_between (show 1 < (s (n+1)+1)/(s n+1) by
    rw [one_lt_div (by linarith [p n] : 0 < s n+1)]
    linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have z : q*s n < s (n+1) := by
    linarith [(lt_div_iff₀ (by linarith [p n] : 0 < s n+1)).mp q0]
  have hp : 0 < s (n+1) := (p n).trans_lt hn
  refine Or.inr ⟨q,(s (n+1)/2)/q^(n+1),n+1,hq,by positivity,?_⟩
  filter_upwards [b,(v (n+1)).eventually (lt_mem_nhds (half_lt_self hp)),
    ((tendsto_const_nhds (x := q)).mul (v n)).eventually_lt (v (n+1)) z] with x h u r
  intro i hi hm
  have d := h.growth hq0 r.le i hi hm
  apply le_trans _ d
  rw [div_mul_eq_mul_div,mul_div_assoc,div_eq_mul_inv (q^i),← pow_sub₀ q hq0.ne' hi]
  exact mul_le_mul_of_nonneg_right u.le (by positivity)

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

/-- Gram matrix for the consecutive differences along an orbit. -/
def diffPair (K : Y → Y → ℝ) (x : ℕ → Y) (i j : ℕ) :=
  cross K (x (i+1)) (x i) (x (j+1)) (x j)

theorem diffPair.shift {x : ℕ → Y}
    (t : ∀ i j, K (x (i+1)) (x j) = K (x i) (x (j+1))) (i j : ℕ) :
    diffPair K x (i+1) j = diffPair K x i (j+1) := by
  unfold diffPair cross
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (t (i+1) (j+1)) (t (i+1) j))
    (congrArg₂ (· - ·) (t i (j+1)) (t i j))

theorem diffPair.segment {x : ℕ → Y} {m : ℕ}
    (t : ∀ i j, K (x (i+1)) (x j) = K (x i) (x (j+1)))
    (p : ∀ i, i+2 ≤ m → ∀ a, 0 ≤ test K a (x (i+3)) (x (i+2)) (x (i+1)) (x i)) :
    Segment (fun i => diffPair K x i i) m := by
  intro i hi a
  have z : 0 ≤ quadratic a (diffPair K x (i+2) (i+2)) (diffPair K x (i+2) i)
      (diffPair K x i (i+2)) (diffPair K x i i) := p i hi a
  rw [diffPair.shift t (i+1) i,← diffPair.shift t i (i+1)] at z
  unfold quadratic at z
  linarith only [z]

end

/-- One successful comparison controls the entire earlier part of
the segment. It remains valid when either reading is zero. -/
theorem Segment.backward {s : ℕ → ℝ} {m i : ℕ} (p : Segment s m)
    {r : ℝ} (hr : 0 < r) (hi : i+1 ≤ m) (c : s (i+1) ≤ r*s i) :
    ∀ j, j ≤ i → s (j+1) ≤ r*s j := by
  intro j hj
  induction i,hj using Nat.le_induction with
  | base => exact c
  | succ i h ih =>
    apply ih (by omega)
    apply le_of_mul_le_mul_left _ hr
    linarith only [p i hi r,c]

/-- A sparse ratio test on moving indices in actual finite segments.
Only convergence at each fixed index is used. -/
theorem moving_ratio {ι : Type*} {l : Filter ι} [l.NeBot] {s : ℕ → ℝ}
    {M : ι → ℕ} {f : ι → ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (v : ∀ i, Tendsto (fun x => f x i) l (𝓝 (s i)))
    (b : ∀ᶠ x in l, Segment (f x) (M x))
    (t : ∀ n, ∃ᶠ x in l, ∃ i, n ≤ i ∧ i+1 ≤ M x ∧ f x (i+1) ≤ r * f x i) :
    ∀ i, s i ≤ s 0 * r^i := by
  have z (j : ℕ) : s (j+1) ≤ r*s j := by
    apply sub_nonpos.mp
    refine le_of_tendsto_of_frequently ((v (j+1)).sub (tendsto_const_nhds.mul (v j))) ?_
    refine ((t j).and_eventually b).mono ?_
    rintro x ⟨⟨i,hi,ki,c⟩,p⟩
    exact sub_nonpos.mpr (p.backward hr ki c j hi)
  intro i
  induction i with
  | zero => simp
  | succ i h =>
    rw [pow_succ,mul_comm _ r,mul_left_comm]
    exact (z i).trans (mul_le_mul_of_nonneg_left h hr.le)

section
variable {Y : Type*} {K : Y → Y → ℝ} {D : Set Y} {Q : ℝ → ℝ} {f : ℝ → Y}

theorem positive_sum (p : PositiveOn K D) {x y z : Y} (a : x ∈ D) (b : y ∈ D) (c : z ∈ D)
    {m U : ℝ} (hm : 0 < m) (e : cross K y x y x ≤ m^2 * U) (j : cross K z y z y ≤ U) :
    cross K z x z x ≤ (m+1)^2 * U := by
  have t := p.combinations y b x a z c y b m
  have i := mul_le_mul_of_nonneg_left e (show 0 ≤ m+1 by positivity)
  have l := mul_le_mul_of_nonneg_left j (show 0 ≤ m*(m+1) by positivity)
  apply le_of_mul_le_mul_left _ hm
  simp only [test,quadratic,cross] at i l t ⊢
  linarith only [i,l,t]

theorem Path.many_steps (b : Path K D Q f) (p : PositiveOn K D)
    {r u A : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (s : ∀ j : ℕ, stride K f (r+j*u) u ≤ A) (m : ℕ) :
    stride K f r (m*u) ≤ (m:ℝ)^2*A := by
  induction m with
  | zero => simp [stride,cross]
  | succ m ih =>
    by_cases h : m = 0
    · simpa [h] using s 0
    have v : 0 < (m:ℝ) := by positivity
    rw [Nat.cast_succ,add_mul,one_mul]
    unfold stride
    rw [← add_assoc]
    exact positive_sum p (b.inside _ hr) (b.inside _ (by positivity))
      (b.inside _ (by positivity)) v ih (s m)

theorem Path.group_steps (b : Path K D Q f) (p : PositiveOn K D)
    {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (l : r ≤ 1) {m : ℕ} (q : r^m ≤ 1/16)
    (u : ∀ i : ℕ, stride K f (h*i) h ≤ stride K f 0 h * r^i) :
    sparse K f (m*h) := by
  have n := b.stride_positive p le_rfl hh
  refine ⟨(m:ℝ)^2 * stride K f 0 h,Eventually.frequently (Eventually.of_forall ?_)⟩
  intro i
  rw [mul_assoc ((m:ℝ)^2)]
  apply b.many_steps p (by positivity) hh
  intro j
  have a := u (m*i+j)
  rw [Nat.cast_add,Nat.cast_mul,show h*(↑m*↑i+↑j) = ↑m*h*↑i+↑j*h by ring] at a
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ n
  refine (pow_le_pow_of_le_one hr.le l (Nat.le_add_right (m*i) j)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) q i

end

/-- Each normalized initial reading contributes at most 2^(-j-1).
Only a finite number of terms is ever taken. -/
def share (j : ℕ) (x : ℝ) := (1/2:ℝ)^(j+1) / (1 + |x|)

def total (f : ℕ → ℕ → ℝ) (M i : ℕ) :=
  ∑ j ∈ Finset.range M, share j (f j 0) * f j i

theorem share_pos (j : ℕ) (x : ℝ) : 0 < share j x := by
  unfold share
  positivity

theorem share_continuous (j : ℕ) : Continuous (share j) :=
  continuous_const.div (continuous_const.add continuous_id.abs) (fun x => (by positivity : 1 + |x| ≠ 0))

theorem total_zero (f : ℕ → ℕ → ℝ) (M : ℕ) : total f M 0 ≤ 1 := by
  have a : total f M 0 ≤ 1 - (1/2:ℝ)^M := by
    induction M with
    | zero => simp [total]
    | succ M ih =>
      have s : share M (f M 0) * (1+|f M 0|) = (1/2:ℝ)^(M+1) :=
        div_mul_cancel₀ _ (by positivity)
      have t : f M 0 ≤ 1+|f M 0| := by linarith [le_abs_self (f M 0)]
      have z := mul_le_mul_of_nonneg_left t (share_pos M (f M 0)).le
      rw [s,pow_succ] at z
      unfold total at ih ⊢
      rw [Finset.sum_range_succ,pow_succ]
      linarith only [z,ih]
  exact a.trans (sub_le_self _ (by positivity))

theorem total_mono {f : ℕ → ℕ → ℝ} (p : ∀ j i, 0 ≤ f j i) {M N : ℕ} (le : M ≤ N) (i : ℕ) :
    total f M i ≤ total f N i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
    (fun j _ _ => mul_nonneg (share_pos j _).le (p _ _))

theorem total_single {f : ℕ → ℕ → ℝ} (p : ∀ j i, 0 ≤ f j i) {j M : ℕ} (h : j < M) (i : ℕ) :
    share j (f j 0) * f j i ≤ total f M i :=
  Finset.single_le_sum (f := fun a => share a (f a 0) * f a i)
    (fun a _ => mul_nonneg (share_pos a _).le (p _ _)) (Finset.mem_range.mpr h)

theorem total_segment {f : ℕ → ℕ → ℝ} {M n : ℕ}
    (h : ∀ j ∈ Finset.range M, Segment (f j) n) : Segment (total f M) n := by
  intro i hi a
  simp only [total,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  linarith only [mul_le_mul_of_nonneg_left (h j hj i hi a) (share_pos j (f j 0)).le]

section
theorem Segment.endpoint {s : ℕ → ℝ} {n i : ℕ} (a : Segment s n) (hi : i+1 ≤ n)
    (h : s (i+1) ≤ s i + 1/((i:ℝ)+1)) : s i ≤ s 0 + 1 := by
  let δ := 1/((i:ℝ)+1)
  have r (j : ℕ) (hj : j ≤ i) : s (j+1) ≤ s j + δ := by
    have aux (k : ℕ) (hk : j ≤ k) (t : k+1 ≤ n) (e : s (k+1) ≤ s k + δ) :
        s (j+1) ≤ s j + δ := by
      induction k,hk using Nat.le_induction with
      | base => exact e
      | succ k hk ih =>
        apply ih (by omega)
        linarith only [e,a k t 1]
    exact aux i hj hi h
  have u (j : ℕ) (hj : j ≤ i) : s j ≤ s 0 + j*δ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),r j (by omega)]
  have e : (i:ℝ)*δ ≤ 1 := by
    rw [show (i:ℝ)*δ = i/((i:ℝ)+1) by unfold δ; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  exact (u i le_rfl).trans (add_le_add le_rfl e)

variable {ι : Type*} {l : Filter ι} {f : ι → ℕ → ℕ → ℝ} {s : ℕ → ℕ → ℝ}
  {H : ι → ℕ}

theorem total_limit (v : ∀ j i, Tendsto (fun x => f x j i) l (𝓝 (s j i))) (M i : ℕ) :
    Tendsto (fun x => total (f x) M i) l (𝓝 (total s M i)) := by
  exact tendsto_finsetSum _ fun j _ =>
    (((share_continuous j).tendsto _).comp (v j 0)).mul (v j i)

/-- Growing finite tests on arbitrarily large boxes. The index and
box are allowed to vary together. -/
def Panels (l : Filter ι) (H : ι → ℕ) (f : ι → ℕ → ℕ → ℝ) : Prop :=
  ∀ M, ∃ᶠ x in l, ∃ i, M ≤ i ∧ i ≤ H x ∧ total (f x) M i ≤ 2

def Comparisons (l : Filter ι) (H : ι → ℕ) (f : ι → ℕ → ℕ → ℝ) : Prop :=
  ∀ M, ∃ᶠ x in l, ∃ i, M ≤ i ∧ i+1 ≤ H x ∧
    total (f x) M (i+1) ≤ total (f x) M i + 1/((i:ℝ)+1)

theorem Comparisons.panels (a : Comparisons l H f)
    (b : ∀ j, ∀ᶠ x in l, Segment (f x j) (H x)) : Panels l H f := by
  intro M
  have u : ∀ᶠ x in l, Segment (total (f x) M) (H x) := by
    have t := (eventually_all_finset (Finset.range M)).mpr (fun j _ => b j)
    exact t.mono fun _ e => total_segment e
  refine ((a M).and_eventually u).mono ?_
  rintro x ⟨⟨i,h,k,t⟩,e⟩
  refine ⟨i,h,by omega,?_⟩
  linarith only [e.endpoint k t,total_zero (f x) M]

end

section
variable {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℕ → ℕ → ℝ} {s : ℕ → ℕ → ℝ}
  {H : ι → ℕ}

/-- If one limiting sequence increases, a single fixed prefix of
trials forces exponential growth in every longer sum. -/
theorem total_obstruction (p : ∀ x j i, 0 ≤ f x j i)
    (v : ∀ j i, Tendsto (fun x => f x j i) l (𝓝 (s j i)))
    (b : ∀ j, ∀ᶠ x in l, Segment (f x j) (H x))
    {j : ℕ} (e : ¬ Antitone (s j)) :
    ∃ (q A : ℝ) (n : ℕ), 1 < q ∧ 0 < A ∧ ∀ᶠ x in l,
      ∀ M, j < M → ∀ i, n ≤ i → i ≤ H x → A*q^i ≤ total (f x) M i := by
  have u (i : ℕ) : 0 ≤ s j i := ge_of_tendsto (v j i) (Eventually.of_forall fun x => p x j i)
  obtain ⟨q,A,n,hq,hA,a⟩ := (matrix_dichotomy u (v j) (b j)).resolve_left e
  have r := share_pos j (s j 0)
  have z := ((share_continuous j).tendsto _).comp (v j 0)
  refine ⟨q,(share j (s j 0)/2)*A,n,hq,by positivity,?_⟩
  filter_upwards [a,z.eventually (lt_mem_nhds (half_lt_self r))] with x t y
  intro M hM i hi h
  rw [mul_assoc]
  have q0 : 0 < q := zero_lt_one.trans hq
  exact (mul_le_mul y.le (t i hi h) (by positivity) (share_pos j _).le).trans
    (total_single (p x) hM i)

theorem Panels.antitone (a : Panels l H f) (p : ∀ x j i, 0 ≤ f x j i)
    (v : ∀ j i, Tendsto (fun x => f x j i) l (𝓝 (s j i)))
    (b : ∀ j, ∀ᶠ x in l, Segment (f x j) (H x)) (j : ℕ) : Antitone (s j) := by
  by_contra e
  obtain ⟨q,A,n,hq,hA,t⟩ := total_obstruction p v b e
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually (eventually_gt_atTop (2/A)))
  let M := max (j+1) (max m n)
  obtain ⟨x,⟨i,li,hi,u⟩,h⟩ := ((a M).and_eventually t).exists
  have r := (div_lt_iff₀ hA).mp (hm i (by dsimp [M] at li; omega))
  rw [mul_comm] at r
  exact r.not_ge ((h M (by dsimp [M]; omega) i (by dsimp [M] at li; omega) hi).trans u)

theorem comparisons_of_antitone (v : ∀ j i, Tendsto (fun x => f x j i) l (𝓝 (s j i)))
    (d : Tendsto H l atTop) (a : ∀ j, Antitone (s j)) : Comparisons l H f := by
  intro M
  have t : total s M (M+1) < total s M M + 1/((M:ℝ)+1) := by
    refine lt_add_of_le_of_pos ?_ (by positivity)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (a j (Nat.le_succ M)) (share_pos j _).le
  have e := (total_limit v M (M+1)).eventually_lt
    ((total_limit v M M).add tendsto_const_nhds) t
  apply Eventually.frequently
  filter_upwards [e,d.eventually (eventually_ge_atTop (M+1))] with x hx u
  exact ⟨M,le_rfl,u,hx.le⟩

end

/-- One subsequence works for the whole family, and continues
to work after *any* further volume refinement. The mesh limit
remains the inner limit. -/
theorem Panels.select {H : ℕ → ℕ} {f : ℕ × ℕ → ℕ → ℕ → ℝ}
    (p : ∀ x j i, 0 ≤ f x j i)
    (a : Panels (atTop.curry atTop) (fun x : ℕ × ℕ => H x.1) f) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ v : ℕ → ℕ, StrictMono v →
      Panels (atTop.curry atTop) (fun x : ℕ × ℕ => H (u (v x.1)))
        (fun x => f (u (v x.1),x.2)) := by
  have t (M : ℕ) : ∃ᶠ m : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∃ i, M ≤ i ∧ i ≤ H m ∧ total (f (m,N)) M i ≤ 2 :=
    (frequently_curry_iff _).mp (a M)
  obtain ⟨u,hu,b⟩ := extraction_forall_of_frequently t
  refine ⟨u,hu,?_⟩
  intro v hv M
  apply (frequently_curry_iff _).mpr
  apply Eventually.frequently
  filter_upwards [hv.tendsto_atTop.eventually (eventually_ge_atTop M)] with n e
  refine (b (v n)).mono ?_
  rintro N ⟨i,d,h,g⟩
  exact ⟨i,e.trans d,h,(total_mono (p _) e i).trans g⟩

/-- Successful tests along a subsequence also give successful tests
along the original periods. -/
theorem Panels.unselect {H : ℕ → ℕ} {f : ℕ × ℕ → ℕ → ℕ → ℝ}
    {u : ℕ → ℕ} (hu : StrictMono u)
    (a : Panels (atTop.curry atTop) (fun x : ℕ × ℕ => H (u x.1))
      (fun x => f (u x.1,x.2))) :
    Panels (atTop.curry atTop) (fun x : ℕ × ℕ => H x.1) f := by
  intro M
  apply (frequently_curry_iff _).mpr
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,e⟩ := (((frequently_curry_iff _).mp (a M)).and_eventually
    (hu.tendsto_atTop.eventually (eventually_ge_atTop n))).exists
  exact ⟨u j,e.2,e.1⟩

section
/-- Second forward difference on a physical time grid. -/
def secondDiff (q : ℕ → ℝ) (i : ℕ) := q i - 2*q (i+1) + q (i+2)

def DiscreteConvex (q : ℕ → ℝ) (n : ℕ) : Prop := ∀ i, i+2 ≤ n → 0 ≤ secondDiff q i

variable {q : ℕ → ℝ} {n : ℕ}

theorem DiscreteConvex.slope (a : DiscreteConvex q n) {i j : ℕ} (h : i ≤ j) (v : j+1 ≤ n) :
    q (i+1) - q i ≤ q (j+1) - q j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have u := a j v
    unfold secondDiff at u
    linarith only [ih (by omega),u]

theorem DiscreteConvex.bound (a : DiscreteConvex q n) {C : ℝ} (l : q 0 ≤ C) (r : q n ≤ C)
    {i : ℕ} (hi : i ≤ n) : q i ≤ C := by
  by_contra! h
  have t : ∃ j < i, q j < q (j+1) := by
    by_contra! e
    have d (k : ℕ) (hk : k ≤ i) : q k ≤ C := by
      induction k with
      | zero => exact l
      | succ k ih => exact (e k hk).trans (ih (by omega))
    exact h.not_ge (d i le_rfl)
  obtain ⟨j,hj,e⟩ := t
  have u (k : ℕ) (hk : i ≤ k) (b : k ≤ n) : C < q k := by
    induction k,hk using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      linarith only [e,a.slope (hj.le.trans hk) b,ih (by omega)]
  exact r.not_gt (u n hi le_rfl)

theorem DiscreteConvex.symmetric (a : DiscreteConvex q n) (j r : ℕ) (hj : r ≤ j) (ht : j+r ≤ n) :
    2*q j ≤ q (j-r)+q (j+r) := by
  induction r with
  | zero => simp only [tsub_zero,add_zero,two_mul,le_refl]
  | succ r ih =>
    have u := a.slope (show j-(r+1) ≤ j+r by omega) ht
    rw [show j-(r+1)+1 = j-r by omega] at u
    rw [← Nat.add_assoc]
    linarith only [u,ih (by omega) (by omega)]

theorem DiscreteConvex.quadratic {g : ℕ → ℝ} {d : ℝ} (hz : g 0 = 0) (h₁ : g 1 = d)
    (h : ∀ i, i+2 ≤ n → 2*d ≤ secondDiff g i) (r : ℕ) (t : r ≤ n) :
    (r:ℝ)^2 * d ≤ g r := by
  have slope (i : ℕ) (e : i+1 ≤ n) : (2*(i:ℝ)+1)*d ≤ g (i+1)-g i := by
    induction i with
    | zero => simp [hz,h₁]
    | succ i ih =>
      rw [Nat.cast_succ]
      have l := h i e
      unfold secondDiff at l
      linarith only [ih (by omega),l]
  induction r with
  | zero => simp [hz]
  | succ r ih =>
    rw [Nat.cast_succ]
    linarith only [slope r t,ih (by omega)]

end

/-- A bound on endpoints at distance r gives an inverse-square
estimate for the central second difference. The only convexity needed
here is that of the second differences themselves. -/
theorem central_second {q : ℕ → ℝ} {j : ℕ}
    (h : DiscreteConvex (secondDiff q) (2*j)) :
    ((j:ℝ)+1)^2 * secondDiff q j ≤ q 0 + q (2*j+2) - 2*q (j+1) := by
  let g := fun r : ℕ => q (j+1-r) + q (j+1+r) - 2*q (j+1)
  have a : g 0 = 0 := by simp only [g,tsub_zero,add_zero]; ring
  have b : g 1 = secondDiff q j := by simp only [g,Nat.add_sub_cancel,secondDiff]; ring
  have t (i : ℕ) (hi : i+2 ≤ j+1) : 2*secondDiff q j ≤ secondDiff g i := by
    have e := h.symmetric j (i+1) (by omega) (by omega)
    apply e.trans
    apply le_of_eq
    simp only [secondDiff,g]
    rw [show j+1-(i+2) = j-(i+1) by omega, show j+1-(i+1) = j-(i+1)+1 by omega,
      show j+1-i = j-(i+1)+2 by omega, show j+1+i = j+(i+1) by omega,
      show j+1+(i+1) = j+(i+1)+1 by omega, show j+1+(i+2) = j+(i+1)+2 by omega]
    ring
  have f := DiscreteConvex.quadratic a b t (j+1) le_rfl
  rw [Nat.cast_succ] at f
  simpa only [g,Nat.sub_self,show j+1+(j+1) = 2*j+2 by omega] using f

section
variable {Y : Type*} {K : Y → Y → ℝ} {x : ℕ → Y}

def diagonalAt (K : Y → Y → ℝ) (x : ℕ → Y) (j : ℕ) := K (x j) (x j)

theorem transfer_all (t : ∀ i j, K (x (i+1)) (x j) = K (x i) (x (j+1))) (i j : ℕ) :
    K (x i) (x j) = K (x 0) (x (i+j)) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => rw [t,ih,show i+1+j = i+(j+1) by omega]

theorem transfer_cross (t : ∀ i j, K (x (i+1)) (x j) = K (x i) (x (j+1)))
    (i j k : ℕ) (h : i+j = 2*k) :
    cross K (x (i+2)) (x i) (x (j+2)) (x j) = secondDiff (diagonalAt K x) k := by
  simp only [cross,secondDiff,diagonalAt,transfer_all t (i+2),transfer_all t i,
    transfer_all t (k+2),transfer_all t (k+1),transfer_all t k]
  rw [show i+2+(j+2) = k+2+(k+2) by omega,show i+2+j = k+1+(k+1) by omega,
    show i+(j+2) = k+1+(k+1) by omega,show i+j = k+k by omega]
  ring

theorem diagonal_convex {n : ℕ}
    (t : ∀ i j, K (x (i+1)) (x j) = K (x i) (x (j+1)))
    (a : ∀ i, i+2 ≤ n → 0 ≤ test K 0 (x (i+2)) (x i) (x (i+2)) (x i)) :
    DiscreteConvex (diagonalAt K x) n := by
  intro i hi
  rw [← transfer_cross t i i i (by omega)]
  simpa only [test,quadratic,zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    using a i hi

theorem second_convex {n : ℕ}
    (t : ∀ i j, K (x (i+1)) (x j) = K (x i) (x (j+1)))
    (a : ∀ i, i+2 ≤ n → 0 ≤ test K 1 (x (i+4)) (x (i+2)) (x (i+2)) (x i)) :
    DiscreteConvex (secondDiff (diagonalAt K x)) n := by
  intro i hi
  have e := a i hi
  rw [test,transfer_cross t (i+2) (i+2) (i+2) (by omega),
    transfer_cross t (i+2) i (i+1) (by omega),
    transfer_cross t i (i+2) (i+1) (by omega),
    transfer_cross t i i i (by omega),quadratic] at e
  change 0 ≤ secondDiff (diagonalAt K x) i - 2 * secondDiff (diagonalAt K x) (i+1) + secondDiff (diagonalAt K x) (i+2)
  linarith only [e]

end

/-- Sum all even second differences, with their distance from
the starting point as weight. Only convexity of the original sequence
is needed for this estimate. -/
theorem DiscreteConvex.sum_even {q : ℕ → ℝ} {m : ℕ}
    (h : DiscreteConvex q (2*(2*m+1))) :
    ∑ i ∈ Finset.range (m+1), (2*(i:ℝ)+1)*secondDiff q (2*i) ≤
      q 0 + q (2*(2*m+1)) - 2*q (2*m+1) := by
  let g := fun i : ℕ => q 0 - q i + i*(q (i+1)-q i)
  have dg (i : ℕ) : g (i+1) = g i + (i+1:ℝ)*secondDiff q i := by
    simp only [g,secondDiff,Nat.cast_succ]
    ring
  have left (n : ℕ) (t : n ≤ m) :
      ∑ i ∈ Finset.range (n+1), (2*(i:ℝ)+1)*secondDiff q (2*i) ≤ g (2*n+1) := by
    induction n with
    | zero =>
      simp [g,secondDiff]
      <;> linarith
    | succ n ih =>
      have v : g (2*n+1) ≤ g (2*(n+1)) := by
        rw [show 2*(n+1) = 2*n+1+1 by omega,dg (2*n+1)]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (h (2*n+1) (by omega)))
      rw [Finset.sum_range_succ,dg,Nat.cast_mul,Nat.cast_ofNat]
      exact add_le_add (le_trans (ih (by omega)) v) le_rfl
  let i := 2*m+1
  have right (n : ℕ) (t : n ≤ i) : (n:ℝ)*(q (i+1)-q i) ≤ q (i+n)-q i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have u := h.slope (Nat.le_add_right i n) (by unfold i at t ⊢; omega)
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [u,ih (by omega)]
  refine (left m le_rfl).trans ?_
  have r := right i le_rfl
  rw [← two_mul] at r
  change q 0 - q i + i * (q (i+1)-q i) ≤ q 0 + q (2*i) - 2*q i
  linarith only [r]

end
end Theory.WilsonHankel
