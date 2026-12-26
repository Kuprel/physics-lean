import math.WilsonCopyForce
import math.WilsonWeakCharge

/-!
# The string tensions of all charges at weak coupling, without clustering

Let P be any limit of the Wilson theories on cubic periodic lattices of even side in d = D + 3
dimensions, with a compact gauge group G and a faithful unitary representation ρ of dimension N in
the action. Put l = N²/β. Let S be a representation in which the centre acts as in ρ⊗ᵐ: if ρ(z) = a
then S(z) = aᵐ. If 4 m² l ≤ 1, then the string tension of S satisfies the bounds for ρ
(`math.WilsonSharp`) with m² l in place of l:

* σ_S ≤ C (m² l)^(d-1) for d ≥ 4 (`Limit.power_dim`), and σ_S ≤ 7·10²¹ (m² l)³ for d = 4
  (`Limit.power_cube`);
* σ_S ≤ C (m² l)^(d-1) log(1/(m² l))^(d-2) for d ≥ 3 (`Limit.power_dim_log`).

The constants depend only on d. For SU(n) every irreducible representation with N-ality k satisfies
these bounds with m = min(k,n-k) (`special_dim`), so all irreducible representations do with
m = ⌊n/2⌋ (`every_dim`). In contrast to `math.WilsonWeakCharge` it is not assumed that P clusters.
The price is the factor m^(2(d-1)) in place of m.

The proof is the one for ρ, with a tensor product of m copies of ρ in the loops. The copies get
independent noise, see `math.WilsonCopyStep`.

These are upper bounds. No string tension is shown to be positive.
-/

set_option autoImplicit false

namespace Theory.WilsonCopies
open MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonTension Theory.WilsonLoom Theory.WilsonPerimeter
open Theory.WilsonSharp Theory.WilsonScreening Theory.WilsonStrongCoupling
open scoped Matrix Kronecker
noncomputable section

/-! ## Tensor powers -/

section
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- The slot A ↦ A ⊗ 1. -/
def fore (N I : Type) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] : Slot N (N × I) where
  toFun A := A ⊗ₖ (1 : Matrix I I ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    have := Matrix.mul_kronecker_mul A B (1 : Matrix I I ℂ) (1 : Matrix I I ℂ)
    rwa [Matrix.one_mul] at this
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,
      Matrix.one_kronecker_one]
  map_star' A := by
    change Aᴴ ⊗ₖ (1 : Matrix I I ℂ) = (A ⊗ₖ (1 : Matrix I I ℂ))ᴴ
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

/-- The slot B ↦ 1 ⊗ B. -/
def aft (N I : Type) [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] : Slot I (N × I) where
  toFun B := (1 : Matrix N N ℂ) ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    have := Matrix.mul_kronecker_mul (1 : Matrix N N ℂ) (1 : Matrix N N ℂ) A B
    rwa [Matrix.one_mul] at this
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  map_star' A := by
    change (1 : Matrix N N ℂ) ⊗ₖ Aᴴ = ((1 : Matrix N N ℂ) ⊗ₖ A)ᴴ
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The tensor power ρ⊗ᵐ is a product of m slots. -/
theorem exists_cable [Nonempty N] (R : Colour G N) (m : ℕ) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Nonempty L) (V : Colour G L)
      (J : Fin m → Slot N L), Cabled J R V ∧
        ∀ (g : G) (a : ℂ), R.ρ g = a • 1 → V.ρ g = a^m • 1 := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,inferInstance,plain,fun j => j.elim0,fun g => ?_,
      fun g a _ => ?_⟩
    · rw [List.ofFn_zero,List.prod_nil]
      rfl
    rw [pow_zero,one_smul]
    rfl
  | succ m ih =>
    obtain ⟨L,_,_,_,V,J,c,s⟩ := ih
    refine ⟨N × L,inferInstance,inferInstance,inferInstance,tensor R V,
      Fin.cons (fore N L) fun j => (aft N L).comp (J j),fun g => ?_,fun g a k => ?_⟩
    · rw [List.ofFn_succ,List.prod_cons]
      simp only [Fin.cons_zero,Fin.cons_succ]
      have e : (List.ofFn fun j => ((aft N L).comp (J j)) (R.ρ g)).prod = aft N L (V.ρ g) := by
        rw [c,map_list_prod,List.map_ofFn]
        rfl
      rw [e]
      change R.ρ g ⊗ₖ V.ρ g = (R.ρ g ⊗ₖ 1) * (1 ⊗ₖ V.ρ g)
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [pow_succ']
    exact tensor_scalar k (s g a k)

end

/-! ## The noise of m copies -/

theorem exp_less {x : ℝ} (h : x ≤ 1/100) : Real.exp x ≤ 100/99 := by
  have a := Real.add_one_le_exp (-x)
  have b := Real.exp_pos x
  have c : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith only [a,b,c,h]

/-- The noise of m copies is at most m² times the noise of one, up to one percent. -/
theorem copies_noise {m : ℕ} (hm : 0 < m) {l : ℝ} (l0 : 0 < l) (s : 2*((m:ℝ)^2*l) ≤ 1/100) :
    0 < (1 + 2*(m*l))^m - 1 ∧ (1 + 2*(m*l))^m - 1 ≤ 100/99*(2*((m:ℝ)^2*l)) := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have p : 0 < 2*(m*l) := by positivity
  refine ⟨sub_pos.mpr (one_lt_pow₀ (by linarith only [p]) hm.ne'),?_⟩
  let x := 2*((m:ℝ)^2*l)
  have x0 : 0 ≤ x := by positivity
  have a : (1 + 2*(m*l))^m ≤ Real.exp x := by
    have e : x = m * (2*(m*l)) := by change 2*((m:ℝ)^2*l) = _; ring
    rw [e,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (2*(m*l))]) m
  have b : Real.exp x - 1 ≤ x * Real.exp x := by
    have k := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at k
    linarith only [k]
  have c := mul_le_mul_of_nonneg_left (exp_less s) x0
  change _ ≤ 100/99*x
  linarith only [a,b,c]

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {m : ℕ} {J : Fin m → Slot N I} {R : Colour G N} {S : Colour G I} {w : ℕ}

/-- **The string tension of a product of m slots is at most the coupling, times m², divided by the
number of sites of a cross section**, as long as the square loops of ρ of the width of the cross
section have a loss small compared with 1/m². -/
theorem _root_.Theory.WilsonVacuum.Limit.cable_width (l : Limit R ν β P)
    (inj : Function.Injective R.ρ) (c : Cabled J R S) (hm : 0 < m) (hβ : 0 < β) (hw : 1 ≤ w)
    (s : 250 * (Extra.D+2) * (w+1) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1)
    (g : (m:ℝ)^2 * (4 * (2*(rects : ℕ)+1)^2 * lack R P (w+1) (w+1)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) / w^(Extra.D+1) := by
  have := l.prob
  have : Nonempty (Fin w) := ⟨⟨0,hw⟩⟩
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have w1 : (1:ℝ) ≤ w := Nat.one_le_cast.mpr hw
  have l0 : 0 < (Fintype.card N : ℝ)^2/β := by positivity
  obtain ⟨q,hq⟩ : ∃ q, q = (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) := ⟨_,rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  rw [← hq] at s ⊢
  let L := (Extra.D+2) * (w+1)
  have Le : (L : ℝ) = (Extra.D+2) * (w+1) := by
    change (((Extra.D+2) * (w+1) : ℕ) : ℝ) = _
    push_cast
    ring
  have L4 : (4:ℝ) ≤ L := by rw [Le]; nlinarith only [d0,w1]
  let κ := 2*q*L
  have κ0 : 0 ≤ κ := by positivity
  have κe : κ = 2*q*((Extra.D+2)*(w+1)) := by change 2*q*(L:ℝ) = _; rw [Le]
  have κ1 : κ ≤ 1/125 := by rw [κe]; linarith only [s]
  have small : 2*q ≤ 1/100 := by
    have := mul_le_mul_of_nonneg_left L4 (show 0 ≤ 2*q by positivity)
    change 2*q*(L:ℝ) ≤ _ at κ1
    linarith only [this,κ1,q0]
  -- the noise of m copies
  obtain ⟨y0,y1⟩ := copies_noise hm l0 (by rw [← hq]; exact small)
  rw [← hq] at y1
  obtain ⟨y,hy⟩ : ∃ y, y = (1 + 2*(m*((Fintype.card N : ℝ)^2/β)))^m - 1 := ⟨_,rfl⟩
  rw [← hy] at y0 y1
  let a := 2*Fintype.card N/y
  have a0 : 0 < a := by positivity
  have ya : 2*Fintype.card N/a = y := by
    change 2*(Fintype.card N : ℝ)/(2*Fintype.card N/y) = y
    field_simp
  have e : (1 + 2*Fintype.card N/(β/(Fintype.card N*m)))^m = 1 + 2*Fintype.card N/a := by
    rw [ya,hy]
    have : 2*(Fintype.card N : ℝ)/(β/(Fintype.card N*m)) = 2*(m*((Fintype.card N : ℝ)^2/β)) := by
      field_simp
    rw [this]
    ring
  have m' : (Fintype.card (Deck w) : ℝ) = (w:ℝ)^(Extra.D+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  have p1 : 1 ≤ (w:ℝ)^(Extra.D+1) := one_le_pow₀ w1
  have p0 : 0 < (w:ℝ)^(Extra.D+1) := lt_of_lt_of_le one_pos p1
  have len (h k : Deck w) (ω : Fin w × Bool) : ((box G w).way h k ω).length ≤ L :=
    strand_length h k ω
  have cost : L * (y * Real.exp (y*L)) ≤ 5/4*κ := by
    have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
    have z : y*L ≤ 100/99*κ := by
      have := mul_le_mul_of_nonneg_right y1 L0
      change _ ≤ 100/99*(2*q*L)
      linarith only [this]
    have ex := exp_less (z.trans (by linarith only [κ1]))
    calc L * (y * Real.exp (y*L)) = y*L * Real.exp (y*L) := by ring
      _ ≤ 100/99*κ * (100/99) := mul_le_mul z ex (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by linarith only [κ0]
  have df := (box G w).defect_le (N := N) a0 len box_count
  rw [ya,m'] at df
  let δ := 5/4*κ/(w:ℝ)^(Extra.D+1)
  have δ0 : 0 ≤ δ := by positivity
  have hδ : (box G w).defect N a ≤ δ := df.trans (div_le_div_of_nonneg_right cost p0.le)
  have δ1 : δ ≤ 1/100 := (div_le_self (by positivity) p1).trans (by linarith only [κ1])
  have hd : (m:ℝ)^2 * (2*((rects : ℕ) * width R P (w+1)) +
      √(2*Fintype.card N) * √(lack R P (w+1) (w+1)))^2 ≤ Fintype.card N/2 := by
    change (m:ℝ)^2 * (2*((rects : ℕ) * width R P (w+1)) + width R P (w+1))^2 ≤ _
    have e : (2*((rects : ℕ) * width R P (w+1)) + width R P (w+1))^2 =
        (2*(rects : ℕ)+1)^2 * width R P (w+1)^2 := by ring
    rw [e,width_sq l]
    have := mul_le_mul_of_nonneg_left g (half_pos n0).le
    linarith only [this]
  obtain ⟨pv,en⟩ := Loom.cable_energy (box G w) l c hβ.le (Nat.le_add_left 1 w) mast_upright
    mast_route (tour_near l hβ.le) hd
  have t := Loom.cable_le (box G w) l inj c hm hβ (Nat.le_add_left 1 w) a0 e δ0 hδ δ1
    (fun h h' ω k k' ω' => ((box G w).excess_le a0 len h h' ω k k' ω').trans (by
      rw [ya]
      linarith only [cost,κ1])) (c.pair (trial_pair mast_upright)) pv en
  have r0 : (0:ℝ) < (w+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos w)
  refine le_of_mul_le_mul_right (t.trans_eq ?_) r0
  change 4*(5/4*κ/(w:ℝ)^(Extra.D+1)) = _
  rw [κe]
  push_cast
  ring

/-! ## The choice of the width -/

/-- The first plaquette, if m² l is not small. -/
theorem cable_first (l : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hb : 0 < β) (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 11 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) := by
  have := l.prob
  have l0 : 0 < (Fintype.card N : ℝ)^2/β :=
    div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb
  have m1 : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr hm)
  have q0 : 0 < (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) := mul_pos (by linarith only [m1]) l0
  have low := le_mul_of_one_le_left l0.le m1
  have a := lack_one l hb 1 (by
    rw [Nat.cast_one,mul_one]
    linarith only [low,small])
  have e := Real.exp_one_lt_d9
  rw [Nat.cast_one,mul_one] at a
  have a' := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right e.le l0.le))
    (sq_nonneg (m:ℝ))
  -- the loss of a plaquette of S
  have cl : Continuous fun x : Cell → G => loop 0 1 0 1 1 x := loop_cont _ _ _ _ _
  have k : 1 - mean S P 1 1 ≤ (m:ℝ)^2 * lack R P 1 1 := by
    have i1 : Integrable (fun x => S.trace (loop 0 1 0 1 1 x)) P := real_int (S.cont_trace.comp cl)
    have i2 : Integrable (fun x => R.trace (loop 0 1 0 1 1 x)) P := real_int (R.cont_trace.comp cl)
    have t := integral_mono ((integrable_const (1:ℝ)).sub i1)
      (((integrable_const (1:ℝ)).sub i2).const_mul ((m:ℝ)^2))
      fun x => cable_trace c (loop 0 1 0 1 1 x)
    change ∫ x, (1 - S.trace (loop 0 1 0 1 1 x)) ∂P ≤
      ∫ x, (m:ℝ)^2 * (1 - R.trace (loop 0 1 0 1 1 x)) ∂P at t
    rw [integral_const_mul,integral_sub (integrable_const _) i1,
      integral_sub (integrable_const _) i2,integral_const,probReal_univ,one_smul] at t
    exact t
  have p := l.colour_pos hb inj S 1 1
  have u := l.loops_le S 1 1
  have f := log_le (c := 4) p u (by linarith only [k,a',small])
  refine (l.colour_rate hb inj S le_rfl le_rfl).trans ?_
  rw [rate,Nat.cast_one,mul_one,div_one]
  linarith only [f,k,a',q0]

/-- The bound of a box with a bound for the inverse of its width. -/
theorem cable_box (l : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hb : 0 < β) (hw : 1 ≤ w) {C x : ℝ} (hC : 10 ≤ C)
    (s : ratio * C * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) * (w+1) ≤ 1)
    (g : lack R P (w+1) (w+1) ≤ C * ((Fintype.card N : ℝ)^2/β) * (w+1)) (hx : 1/(w:ℝ) ≤ x) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) * x^(Extra.D+1) := by
  have l0 : 0 < (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hm) 2)
      (div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb)
  have w0 : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r1 := ratio_ge
  have r0 : 0 < ratio := lt_of_lt_of_le (by positivity) r1
  have a := l.cable_width inj c hm hb hw (by
    refine le_trans ?_ s
    have : 250 * ((Extra.D:ℝ)+2) ≤ ratio * C := by
      have := mul_le_mul_of_nonneg_left hC r0.le
      linarith only [this,r1]
    have := mul_le_mul_of_nonneg_right this (mul_pos l0 (by linarith only [w0] : (0:ℝ) < w+1)).le
    linarith only [this]) (by
    have := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg (m:ℝ)) r0.le)
    change (m:ℝ)^2 * (ratio * _) ≤ 1
    linarith only [this,s])
  refine a.trans ?_
  have e : (1/(w:ℝ))^(Extra.D+1) ≤ x^(Extra.D+1) := pow_le_pow_left₀ (by positivity) hx _
  have k := mul_le_mul_of_nonneg_left e
    (show 0 ≤ 10 * ((Extra.D:ℝ)+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) by positivity)
  refine le_of_eq_of_le ?_ k
  rw [one_div,inv_pow,div_eq_mul_inv]

/-- The trivial region. -/
theorem cable_trivial (l : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hb : 0 < β) (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) {x : ℝ}
    (hx : 1 ≤ x) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) * x^(Extra.D+1) := by
  have l0 : 0 ≤ (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) := by positivity
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have a := cable_first l inj c hm hb small
  have e := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := Extra.D+1) hx)
    (show 0 ≤ 10 * ((Extra.D:ℝ)+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) by positivity)
  have := mul_nonneg d0 l0
  linarith only [a,e,this,l0]

theorem cable_dim_log (h : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hb : 0 < β) (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
      (829440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
        Real.log (1/((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β))))^(Extra.D+1) := by
  have e (q : ℝ) : 829440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * q = 18 * (ratio * 11520000 * q) := by
    rw [ratio_eq]; ring
  rw [e]
  have l0 : 0 < (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hm) 2)
      (div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb)
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r1 := ratio_ge
  have r2 : 1 ≤ ratio * 11520000 := by linarith only [r1,d0]
  have al := le_mul_of_one_le_left l0.le r2
  rcases le_or_gt (4 * (ratio * 11520000 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)))) 1 with s | s
  · obtain ⟨j,j1,b,d⟩ := widest_log l0 al s
    have p1 : 2 ≤ 2^j := by
      calc 2 = 2^1 := rfl
        _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) j1
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 2^j by omega)
    have hw' : (2:ℝ)^j = w+1 := by exact_mod_cast hw
    have k := h.loop_log hb (r := w+1) (T := w+1) (Nat.le_add_left 1 w) le_rfl
    rw [← hw,Nat.clog_pow 2 j (by norm_num),hw] at k
    push_cast at k
    rw [hw'] at b d
    rw [add_sub_cancel_right] at d
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    refine cable_box h inj c hm hb (by omega) (C := 11520000*(1+j)) (by nlinarith only [j0]) ?_ ?_ d
    · linarith only [b]
    exact k.trans_eq (by ring)
  refine cable_trivial h inj c hm hb small ?_
  have t : 1 ≤ Real.log (1/((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β))) := by
    refine log_two_twice.trans (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ l0]
    exact small
  nlinarith only [s,t]

end

section
variable [Deep] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {m : ℕ} {J : Fin m → Slot N I} {R : Colour G N} {S : Colour G I}

theorem cable_dim (h : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hb : 0 < β) (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 *
        ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)))^(Extra.D+1) := by
  have e (q : ℝ) : 125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * q = 4 * (ratio * 7840000 * q) := by
    rw [ratio_eq]; ring
  rw [e]
  have l0 : 0 < (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hm) 2)
      (div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) hb)
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  have r1 := ratio_ge
  have c0 : 0 < ratio * 7840000 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) :=
    mul_pos (by linarith only [r1,d0]) l0
  rcases le_or_gt (4 * (ratio * 7840000 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)))) 1 with s | s
  · obtain ⟨w,w1,b,d⟩ := widest c0 s
    have k := h.loop_le hb (r := w+1) (T := w+1) (Nat.le_add_left 1 w) le_rfl
    push_cast at k
    exact cable_box h inj c hm hb w1 (C := 7840000) (by norm_num) b (k.trans_eq (by ring))
      (d.trans (by linarith only [c0]))
  exact cable_trivial h inj c hm hb small s.le

end

/-! ## Every central character -/

section
variable [Extra] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {m : ℕ} {R : Colour G N} {S : Colour G I}
  (h : Limit R ν β P) (hb : 0 < β) (inj : Function.Injective R.ρ)
  (pow : ∀ z ∈ Subgroup.center G, ∃ a : ℂ, R.ρ z = a • 1 ∧ S.ρ z = a^m • 1)
include h hb inj pow

/-- The string tension of S is the one of ρ⊗ᵐ. -/
theorem power_cable : ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Nonempty L)
    (V : Colour G L) (J : Fin m → Slot N L), Cabled J R V ∧ tension S P = tension V P := by
  obtain ⟨L,_,_,_,V,J,c,s⟩ := exists_cable R m
  refine ⟨L,inferInstance,inferInstance,inferInstance,V,J,c,h.centre_tension hb inj fun z hz => ?_⟩
  obtain ⟨a,h1,h2⟩ := pow z hz
  exact ⟨a^m,h2,s z a h1⟩

/-- If the centre acts trivially, there is no string tension. -/
theorem power_zero (m0 : m = 0) : tension S P = 0 :=
  h.centre_zero hb inj fun z hz => by
    obtain ⟨a,_,h2⟩ := pow z hz
    rw [h2,m0,pow_zero,one_smul]

/-- **In every dimension d ≥ 3 the string tension of a representation in which the centre acts as in
ρ⊗ᵐ is at most a constant times (m² l)^(d-1) log(1/(m² l))^(d-2).** It is not assumed that P
clusters. -/
theorem _root_.Theory.WilsonVacuum.Limit.power_dim_log
    (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
      (829440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
        Real.log (1/((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β))))^(Extra.D+1) := by
  rcases Nat.eq_zero_or_pos m with m0 | hm
  · rw [power_zero h hb inj pow m0,m0]
    simp
  obtain ⟨L,_,_,_,V,J,c,e⟩ := power_cable h hb inj pow
  rw [e]
  exact cable_dim_log h inj c hm hb small

/-- **In dimension 3 it is at most 5·10¹¹ (m² l)² log(1/(m² l)).** -/
theorem _root_.Theory.WilsonVacuum.Limit.power_plane (dim : Extra.D = 0)
    (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 5*10^11 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β))^2 *
      Real.log (1/((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β))) := by
  have a := h.power_dim_log hb inj pow small
  obtain ⟨q,hq⟩ : ∃ q, q = (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) := ⟨_,rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at a small ⊢
  have t : 0 ≤ Real.log (1/q) := by
    rcases q0.eq_or_lt with e | l
    · rw [← e]
      simp
    refine Real.log_nonneg ((one_le_div l).mpr ?_)
    linarith only [small,l]
  simp only [dim,Nat.cast_zero,zero_add,pow_one] at a
  refine a.trans ?_
  have := mul_nonneg (sq_nonneg q) t
  linarith only [this]

end

section
variable [Deep] {G N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} {m : ℕ} {R : Colour G N} {S : Colour G I}
  (h : Limit R ν β P) (hb : 0 < β) (inj : Function.Injective R.ρ)
  (pow : ∀ z ∈ Subgroup.center G, ∃ a : ℂ, R.ρ z = a • 1 ∧ S.ρ z = a^m • 1)
include h hb inj pow

/-- **In every dimension d ≥ 4 the string tension of a representation in which the centre acts as in
ρ⊗ᵐ is at most a constant times (m² l)^(d-1).** It is not assumed that P clusters. -/
theorem _root_.Theory.WilsonVacuum.Limit.power_dim
    (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 *
        ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)))^(Extra.D+1) := by
  rcases Nat.eq_zero_or_pos m with m0 | hm
  · rw [power_zero h hb inj pow m0,m0]
    simp
  obtain ⟨L,_,_,_,V,J,c,e⟩ := power_cable h hb inj pow
  rw [e]
  exact cable_dim h inj c hm hb small

/-- **In dimension 4 it is at most 7·10²¹ (m² l)³.** -/
theorem _root_.Theory.WilsonVacuum.Limit.power_cube (dim : Extra.D = 1)
    (small : 4 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 7*10^21 * ((m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β))^3 := by
  have a := h.power_dim hb inj pow small
  obtain ⟨q,hq⟩ : ∃ q, q = (m:ℝ)^2 * ((Fintype.card N : ℝ)^2/β) := ⟨_,rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  rw [← hq] at a ⊢
  simp only [dim,Nat.cast_one] at a
  refine a.trans ?_
  have e : 10 * (1+2) * q * (125440000 * (1^2+5*1+5)^2 * q)^(1+1) =
      30 * (125440000 * 121)^2 * q^3 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg q0 3)

end

/-! ## SU(n) -/

section
open Theory.SpecialColour
variable [Extra] {n : ℕ} [NeZero n] {β : ℝ} {P : Measure (Cell → SU n)}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {S : Colour (SU n) I} {k : ℕ}

omit [Extra] [Nonempty I] in
theorem nality_power (a : Nality S k) : ∀ z ∈ Subgroup.center (SU n), ∃ c : ℂ,
    (defining n).ρ z = c • 1 ∧ S.ρ z = c^k • 1 := fun z hz => by
  obtain ⟨j,rfl⟩ := centre_powers hz
  refine ⟨Complex.exp (2*Real.pi*Complex.I/n)^j,?_,?_⟩
  · rw [map_pow,nality_defining,pow_one,smul_pow,one_pow]
  rw [map_pow,a,smul_pow,one_pow,← pow_mul,← pow_mul,mul_comm k j]

omit [Extra] [Nonempty I] in
/-- The complex conjugate of a representation with N-ality k has the N-ality n-k. -/
theorem nality_flip (hk : k ≤ n) (a : Nality S k) : Nality (dual S) (n-k) := by
  have u := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  rw [Nality,dual_scalar a]
  congr 1
  have s := u.norm'_eq_one (NeZero.ne n)
  have w : star (Complex.exp (2*Real.pi*Complex.I/n)^k) * Complex.exp (2*Real.pi*Complex.I/n)^k =
      1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,s]
    simp
  have v : Complex.exp (2*Real.pi*Complex.I/n)^(n-k) * Complex.exp (2*Real.pi*Complex.I/n)^k =
      1 := by
    rw [← pow_add,Nat.sub_add_cancel hk,u.pow_eq_one]
  exact mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) (w.trans v.symm)

omit [Nonempty I] [NeZero n] in
theorem dual_same (S : Colour (SU n) I) : tension (dual S) P = tension S P := by
  have m (r T : ℕ) : mean (dual S) P r T = mean S P r T := by simp only [mean,dual_trace]
  simp only [tension,rate,m]

/-- **For SU(n) and d ≥ 3 the string tension of every representation with N-ality k is at most a
constant times (m² l)^(d-1) log(1/(m² l))^(d-2) with m = min(k,n-k)**, in every limit P. -/
theorem special_dim_log (h : Limit (defining n) (haar n) β P) (hb : 0 < β) (hk : k ≤ n)
    (a : Nality S k) (small : 4 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) *
      (829440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) *
        Real.log (1/(((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β))))^(Extra.D+1) := by
  have c : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  rcases min_choice k (n-k) with e | e <;> rw [e] at small ⊢
  · have := h.power_dim_log hb defining_inj (nality_power a) (by rw [c]; exact small)
    rwa [c] at this
  have := h.power_dim_log hb defining_inj (nality_power (nality_flip hk a)) (by rw [c]; exact small)
  rwa [c,dual_same] at this

/-- **For d = 3 it is at most 5·10¹¹ (m² l)² log(1/(m² l)).** -/
theorem special_plane (dim : Extra.D = 0) (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
    (hk : k ≤ n) (a : Nality S k)
    (small : 4 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 5*10^11 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β))^2 *
      Real.log (1/(((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β))) := by
  have c : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  rcases min_choice k (n-k) with e | e <;> rw [e] at small ⊢
  · have := h.power_plane hb defining_inj (nality_power a) dim (by rw [c]; exact small)
    rwa [c] at this
  have := h.power_plane hb defining_inj (nality_power (nality_flip hk a)) dim
    (by rw [c]; exact small)
  rwa [c,dual_same] at this

end

section
open Theory.SpecialColour
variable [Deep] {n : ℕ} [NeZero n] {β : ℝ} {P : Measure (Cell → SU n)}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {S : Colour (SU n) I} {k : ℕ}

/-- **For SU(n) and d ≥ 4 the string tension of every representation with N-ality k is at most a
constant times (m² l)^(d-1) with m = min(k,n-k)**, in every limit P. -/
theorem special_dim (h : Limit (defining n) (haar n) β P) (hb : 0 < β) (hk : k ≤ n)
    (a : Nality S k) (small : 4 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 10 * (Extra.D+2) * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 *
        (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)))^(Extra.D+1) := by
  have c : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  rcases min_choice k (n-k) with e | e <;> rw [e] at small ⊢
  · have := h.power_dim hb defining_inj (nality_power a) (by rw [c]; exact small)
    rwa [c] at this
  have := h.power_dim hb defining_inj (nality_power (nality_flip hk a)) (by rw [c]; exact small)
  rwa [c,dual_same] at this

/-- **For d = 4 it is at most 7·10²¹ (m² l)³.** -/
theorem special_cube (dim : Extra.D = 1) (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
    (hk : k ≤ n) (a : Nality S k)
    (small : 4 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β)) ≤ 1) :
    tension S P ≤ 7*10^21 * (((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β))^3 := by
  have c : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  rcases min_choice k (n-k) with e | e <;> rw [e] at small ⊢
  · have := h.power_cube hb defining_inj (nality_power a) dim (by rw [c]; exact small)
    rwa [c] at this
  have := h.power_cube hb defining_inj (nality_power (nality_flip hk a)) dim
    (by rw [c]; exact small)
  rwa [c,dual_same] at this

omit [Deep] in
theorem half_charge {n k : ℕ} (hk : k ≤ n) {β : ℝ} (hb : 0 < β) :
    ((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β) ≤ (n:ℝ)^4/(4*β) := by
  have a : 2 * min k (n-k) ≤ n := by omega
  have a' : 2 * ((min k (n-k) : ℕ) : ℝ) ≤ n := by exact_mod_cast a
  have b := pow_le_pow_left₀ (by positivity) a' 2
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ (n:ℝ)^2/β by positivity)
  have e : (n:ℝ)^4/(4*β) = (n:ℝ)^2 * ((n:ℝ)^2/β) / 4 := by field_simp
  rw [e]
  linarith only [c]

omit [Deep] in
theorem log_rise {p q : ℝ} (p0 : 0 ≤ p) (pq : p ≤ q) (s : 4 * q ≤ 1) :
    p^2 * Real.log (1/p) ≤ q^2 * Real.log (1/q) := by
  rcases p0.eq_or_lt with e | p0
  · rw [← e]
    have : 0 ≤ Real.log (1/q) := by
      rcases (p0.trans pq).eq_or_lt with e | l
      · rw [← e]
        simp
      exact Real.log_nonneg ((one_le_div l).mpr (by linarith only [s,l]))
    simpa using mul_nonneg (sq_nonneg q) this
  have q0 := p0.trans_le pq
  have l1 : 1 ≤ Real.log (1/q) := by
    rw [Real.le_log_iff_exp_le (one_div_pos.mpr q0)]
    refine Real.exp_one_lt_d9.le.trans ((le_div_iff₀ q0).mpr ?_)
    linarith only [s,q0]
  have l2 : Real.log (1/p) ≤ Real.log (1/q) + (q/p - 1) := by
    have e : 1/p = 1/q * (q/p) := by field_simp
    rw [e,Real.log_mul (one_div_pos.mpr q0).ne' (div_pos q0 p0).ne']
    linarith only [Real.log_le_sub_one_of_pos (div_pos q0 p0)]
  have a := mul_le_mul_of_nonneg_left l2 (sq_nonneg p)
  have e : p^2 * (Real.log (1/q) + (q/p - 1)) = p^2 * Real.log (1/q) + p * (q-p) := by
    field_simp
  rw [e] at a
  have b := mul_le_mul_of_nonneg_left l1 (show 0 ≤ (q-p) * (q+p) from
    mul_nonneg (sub_nonneg.mpr pq) (by linarith only [p0,q0]))
  have c := mul_nonneg (sub_nonneg.mpr pq) q0.le
  linarith only [a,b,c]

omit [Deep] in
/-- **For SU(n) and d = 3 the string tensions of all irreducible representations together are at
most 5·10¹¹ q² log(1/q) with q = n⁴/(4β)**, in every limit P. -/
theorem every_plane [Extra] (dim : Extra.D = 0) {P : Measure (Cell → SU n)}
    (h : Limit (defining n) (haar n) β P) (hb : 0 < β) (small : (n:ℝ)^4 ≤ β)
    (irr : Irreducible S) :
    tension S P ≤ 5*10^11 * ((n:ℝ)^4/(4*β))^2 * Real.log (1/((n:ℝ)^4/(4*β))) := by
  obtain ⟨k,hk,a⟩ := exists_nality irr
  have q := half_charge hk.le hb
  have s : 4 * ((n:ℝ)^4/(4*β)) ≤ 1 := by
    have e : 4 * ((n:ℝ)^4/(4*β)) = (n:ℝ)^4/β := by field_simp
    rw [e]
    exact (div_le_one hb).mpr small
  refine (special_plane dim h hb hk.le a (by linarith only [q,s])).trans ?_
  have := log_rise (show 0 ≤ ((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β) by positivity) q s
  linarith only [this]

/-- **For SU(n) and d ≥ 4 the string tensions of all irreducible representations together are at
most a constant times (n⁴/β)^(d-1)**, in every limit P. The dimension of the representation does not
enter, and it is not assumed that P clusters. -/
theorem every_dim (h : Limit (defining n) (haar n) β P) (hb : 0 < β) (small : (n:ℝ)^4 ≤ β)
    (irr : Irreducible S) :
    tension S P ≤ 10 * (Extra.D+2) * ((n:ℝ)^4/(4*β)) *
      (125440000 * ((Extra.D:ℝ)^2+5*Extra.D+5)^2 * ((n:ℝ)^4/(4*β)))^(Extra.D+1) := by
  obtain ⟨k,hk,a⟩ := exists_nality irr
  have q := half_charge hk.le hb
  have s : 4 * ((n:ℝ)^4/(4*β)) ≤ 1 := by
    have e : 4 * ((n:ℝ)^4/(4*β)) = (n:ℝ)^4/β := by field_simp
    rw [e]
    exact (div_le_one hb).mpr small
  refine (special_dim h hb hk.le a (by linarith only [q,s])).trans ?_
  have d0 : (0:ℝ) ≤ Extra.D := Nat.cast_nonneg _
  gcongr

/-- **For d = 4 they are at most 1.1·10²⁰ (n⁴/β)³.** -/
theorem every_cube (dim : Extra.D = 1) (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
    (small : (n:ℝ)^4 ≤ β) (irr : Irreducible S) :
    tension S P ≤ 11*10^19 * ((n:ℝ)^4/β)^3 := by
  obtain ⟨k,hk,a⟩ := exists_nality irr
  have q := half_charge hk.le hb
  have e : 4 * ((n:ℝ)^4/(4*β)) = (n:ℝ)^4/β := by field_simp
  have s : 4 * ((n:ℝ)^4/(4*β)) ≤ 1 := by
    rw [e]
    exact (div_le_one hb).mpr small
  refine (special_cube dim h hb hk.le a (by linarith only [q,s])).trans ?_
  have p := pow_le_pow_left₀ (show 0 ≤ ((min k (n-k) : ℕ) : ℝ)^2 * ((n:ℝ)^2/β) by positivity) q 3
  have t : 0 ≤ ((n:ℝ)^4/(4*β))^3 := by positivity
  rw [← e]
  linarith only [p,t]

end

end
end Theory.WilsonCopies
