import math.WilsonCentre
import math.WilsonWeakTension
import math.SpecialIrrep

/-!
# The string tension is a function of the centre charge

Let P be a limit of the Wilson theories on cubic periodic lattices of even side in d ≥ 3 dimensions
(`Limit`), with a compact gauge group G, a faithful unitary representation ρ in the action and any
β > 0. Then, for every finite-dimensional unitary representation S of G:

* all mean Wilson loops of S are positive (`Limit.colour_pos`);
* the rates -log W(r,T)/(rT) of large loops of S converge to the string tension
  (`Limit.colour_tendsto`);
* if every element of the centre of G acts in S and in S' as the same scalar, then S and S' have
  the same string tension (`Limit.centre_tension`);
* if the centre acts trivially in S, then the string tension of S is zero (`Limit.centre_zero`).

No irreducibility is needed. The statement is not true for d = 2. It is not true in general if ρ is
not faithful: for G = S₃ and the sign representation in the action, the centre is trivial, but the
theory is a ℤ₂ theory, in which the sign representation has a positive string tension for small β.
The theorem gives no bound for the size of a tension, and nothing about the continuum limit.
-/

set_option autoImplicit false

namespace Theory.WilsonScreening
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonFrames
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling
open Theory.WilsonRail hiding Half
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

section
variable [Extra] {G N I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] {R : Colour G N} {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}
  (h : Limit R ν β P) (hb : 0 < β) (inj : Function.Injective R.ρ)
  (S : Colour G I) (S' : Colour G J)
include h hb

/-- A loop which covers n times m copies of another one. -/
theorem _root_.Theory.WilsonVacuum.Limit.colour_power (r T n m : ℕ) :
    mean S P r T^(n*m) ≤ mean S P (m*r) (n*T) := by
  have a := (h.loops_form S hb.le r).power (h.loops_zero S r) n T
  have b := (h.loops_form S hb.le (n*T)).power (h.loops_zero S _) m r
  rw [h.loops_symm S (n*T),h.loops_symm S (n*T)] at b
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg ((h.loops_form S hb.le r).nonneg T) n) a m).trans b

theorem _root_.Theory.WilsonVacuum.Limit.colour_mono {r r' T T' : ℕ} (hr : r ≤ r')
    (hT : T ≤ T') : mean S P r' T' ≤ mean S P r T := by
  refine (h.loops_anti S hb.le r' hT).trans ?_
  rw [h.loops_symm S r',h.loops_symm S r]
  exact h.loops_anti S hb.le T hr

include inj

/-- **All mean loops of all representations are positive.** -/
theorem _root_.Theory.WilsonVacuum.Limit.colour_pos (r T : ℕ) : 0 < mean S P r T := by
  classical
  have p (n : ℕ) : 0 < mean S P 1 n := by
    let t : C(Cell → G,Frob I) := ⟨fun z => ofMat (S.ρ (path 1 (unit 0) n z)),
      ofMat_cont.comp (S.cont.comp (path_cont 1 (unit 0) n))⟩
    let E : Finset Cell := (Finset.range n).image fun k => (unit 0 + k • unit 1,1)
    have u0 : (unit 0 : Axis → ℤ) 0 = 1 := by simp [unit]
    have tt : Thru R E t := ⟨t.continuous,fun x y k => by
      have e : path 1 (unit 0) n x = path 1 (unit 0) n y := path_local fun l hl =>
        inj (k _ (Finset.mem_image_of_mem (fun k => (unit 0 + k • unit 1,(1:Axis)))
          (Finset.mem_range.mpr hl)))
      change ofMat (S.ρ (path 1 (unit 0) n x)) = ofMat (S.ρ (path 1 (unit 0) n y))
      rw [e]⟩
    have nz : t (fun _ => 1) ≠ 0 := by
      have e : ∀ m, path (G := G) 1 (unit 0) m (fun _ => 1) = 1 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [path,ih,one_mul]
      change ofMat (S.ρ (path 1 (unit 0) n fun _ => 1)) ≠ 0
      rw [e,map_one]
      exact fun k => one_ne_zero (congrArg toMat k)
    have a := h.fold_strict hb (E := E) (fun e he => by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      refine ⟨?_,axis10⟩
      change (unit 0 + k • unit 1 : Axis → ℤ) 0 = 1
      rw [Pi.add_apply,u0]
      simp [unit,axis10.symm]) tt nz
    have b := h.rails S (v := unit 0) (t := 0) (by rw [u0]; simp) n
    have card : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    exact pos_of_mul_pos_right (a.trans_eq b) card.le
  have a := h.colour_power hb S r 1 T 1
  rw [mul_one,one_mul] at a
  refine (pow_pos ?_ T).trans_le a
  rw [h.loops_symm S]
  exact p r

theorem _root_.Theory.WilsonVacuum.Limit.colour_log (r T : ℕ) : 0 ≤ -Real.log (mean S P r T) :=
  neg_nonneg.mpr (Real.log_nonpos (h.colour_pos hb inj S r T).le (h.loops_le S r T))

theorem _root_.Theory.WilsonVacuum.Limit.colour_rate {r T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T) :
    tension S P ≤ rate S P r T := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact ciInf_le (f := fun p : ℕ × ℕ => rate S P (p.1+1) (p.2+1))
    ⟨0,by rintro _ ⟨p,rfl⟩; exact div_nonneg (h.colour_log hb inj S _ _) (by positivity)⟩ (i,j)

theorem _root_.Theory.WilsonVacuum.Limit.colour_nonneg : 0 ≤ tension S P :=
  le_ciInf fun _ => div_nonneg (h.colour_log hb inj S _ _) (by positivity)

/-- **The area law with the string tension**, for all loops, with the constant 1. -/
theorem _root_.Theory.WilsonVacuum.Limit.colour_area (r T : ℕ) :
    mean S P r T ≤ Real.exp (-(tension S P * r * T)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using h.loops_le S 0 T
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using h.loops_le S r 0
  have a := h.colour_rate hb inj S hr hT
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  rw [rate,le_div_iff₀ (by positivity)] at a
  rw [← Real.log_le_iff_le_exp (h.colour_pos hb inj S r T)]
  linarith only [a]

/-- The rate of a loop bounds the rates of all large loops. -/
theorem _root_.Theory.WilsonVacuum.Limit.colour_large {r T n m : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    rate S P n m ≤ (1 + r/n) * (1 + T/m) * rate S P r T := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have cover {k a : ℕ} (ha : 1 ≤ a) : k ≤ (k/a+1)*a ∧ (((k/a+1 : ℕ) : ℝ)) ≤ (k + a)/a := by
    have d := Nat.div_add_mod k a
    have l := Nat.mod_lt k ha
    have e : (k/a+1)*a = a*(k/a) + a := by ring
    refine ⟨by omega,?_⟩
    rw [le_div_iff₀ (by exact_mod_cast ha)]
    have : (k/a+1)*a ≤ k + a := by omega
    exact_mod_cast this
  obtain ⟨a1,a2⟩ := cover (k := n) hr
  obtain ⟨b1,b2⟩ := cover (k := m) hT
  have w := (h.colour_power hb S r T (m/T+1) (n/r+1)).trans (h.colour_mono hb S a1 b1)
  have g := Real.log_le_log (pow_pos (h.colour_pos hb inj S r T) _) w
  rw [Real.log_pow] at g
  have q : (((m/T+1)*(n/r+1) : ℕ) : ℝ) ≤ (m+T)/T * ((n+r)/r) := by
    rw [Nat.cast_mul]
    exact mul_le_mul b2 a2 (Nat.cast_nonneg _) (by positivity)
  have z := mul_le_mul_of_nonneg_right q (h.colour_log hb inj S r T)
  rw [rate,rate,div_le_iff₀ (by positivity)]
  have e : (1 + (r:ℝ)/n) * (1 + T/m) * (-Real.log (mean S P r T) / (r*T)) * (n*m) =
      (m+T)/T * ((n+r)/r) * -Real.log (mean S P r T) := by
    field_simp
  rw [e]
  linarith only [g,z]

/-- **The string tension is the limit of the rates of large loops.** -/
theorem _root_.Theory.WilsonVacuum.Limit.colour_tendsto :
    Tendsto (fun p : ℕ × ℕ => rate S P p.1 p.2) (atTop ×ˢ atTop) (𝓝 (tension S P)) := by
  have big : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    (tendsto_fst.eventually (eventually_ge_atTop 1)).and
      (tendsto_snd.eventually (eventually_ge_atTop 1))
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [big] with p hp
    exact ha.trans_le (h.colour_rate hb inj S hp.1 hp.2)
  obtain ⟨⟨i,j⟩,hq⟩ := exists_lt_of_ciInf_lt ha
  have one (c : ℕ) : Tendsto (fun n : ℕ => 1 + (c:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ)).const_add 1
  have t : Tendsto (fun p : ℕ × ℕ => (1 + ((i+1 : ℕ):ℝ)/p.1) * (1 + ((j+1 : ℕ):ℝ)/p.2) *
      rate S P (i+1) (j+1)) (atTop ×ˢ atTop) (𝓝 (1 * 1 * rate S P (i+1) (j+1))) :=
    (((one (i+1)).comp tendsto_fst).mul ((one (j+1)).comp tendsto_snd)).mul_const _
  rw [one_mul,one_mul] at t
  filter_upwards [big,t.eventually_lt_const hq] with p hp l
  exact (h.colour_large hb inj S (by omega) (by omega) hp.1 hp.2).trans_lt l

variable {S S'}

/-- One of the two inequalities. -/
theorem _root_.Theory.WilsonVacuum.Limit.centre_le
    (same : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, S.ρ z = c • 1 ∧ S'.ρ z = c • 1) :
    tension S P ≤ tension S' P := by
  have s0 := h.colour_nonneg hb inj S
  refine le_ciInf fun ⟨i,j⟩ => ?_
  let r := i+1
  let t := j+1
  change tension S P ≤ rate S' P r t
  have r0 : (0:ℝ) < r := by positivity
  have t0 : (0:ℝ) < t := by positivity
  rw [rate,le_div_iff₀ (by positivity)]
  set σ := tension S P
  set L := -Real.log (mean S' P r t) with hL
  have key (k : ℕ) : σ * (2*((k+1)*r) - 1) * t ≤ 2 * (k+1) * L := by
    have e : (k+1)*r = ((k+1)*r-1)+1 := by
      have : 1 ≤ (k+1)*r := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos i)
      omega
    have a := h.colour_power hb S' r t 2 (k+1)
    have b := h.centre_loops hb inj same s0 (h.colour_area hb inj S) ((k+1)*r-1) t
    rw [← e] at b
    have g := (Real.log_le_iff_le_exp (pow_pos (h.colour_pos hb inj S' r t) _)).mpr (a.trans b)
    have f : (((k+1)*r-1 : ℕ) : ℝ) = (k+1)*r - 1 := by
      have := congrArg (Nat.cast (R := ℝ)) e
      push_cast at this ⊢
      linarith only [this]
    rw [Real.log_pow,f] at g
    push_cast at g
    linarith only [g,hL]
  -- divide by 2(k+1) and let k grow
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (σ * t / (σ * (r*t) - L))
  rw [div_lt_iff₀ (by linarith only [bad])] at hk
  have q := key k
  have d : 0 < σ * (r*t) - L := by linarith only [bad]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m := mul_nonneg k0 d.le
  linarith only [q,hk,m,d]

/-- **The string tension depends only on the action of the centre.** This holds in every limit of
cubic periodic lattices of even side, for d ≥ 3, every compact gauge group and every β > 0, if the
representation in the action is faithful. -/
theorem _root_.Theory.WilsonVacuum.Limit.centre_tension
    (same : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, S.ρ z = c • 1 ∧ S'.ρ z = c • 1) :
    tension S P = tension S' P :=
  (h.centre_le hb inj same).antisymm (h.centre_le hb inj fun z hz =>
    (same z hz).imp fun _ k => k.symm)

/-- **If the centre acts trivially, then the string tension is zero.** -/
theorem _root_.Theory.WilsonVacuum.Limit.centre_zero (triv : ∀ z ∈ Subgroup.center G, S.ρ z = 1) :
    tension S P = 0 := by
  let T : Colour G Unit :=
    { ρ := 1
      cont := continuous_const
      unitary := fun g => by simp }
  rw [h.centre_tension hb inj (S := S) (S' := T) fun z hz => ⟨1,by rw [triv z hz,one_smul],
    by rw [one_smul]; rfl⟩]
  have m (r t : ℕ) : mean T P r t = 1 := by
    have hp := h.prob
    have e (x : Cell → G) : T.trace (loop 0 1 0 r t x) = 1 := by
      simp [Colour.trace,T]
    simp only [mean,e]
    simp
  have z (r t : ℕ) : rate T P r t = 0 := by rw [rate,m]; simp
  simp only [tension,z]
  exact ciInf_const

end

/-! ## SU(n) -/

section
open Theory.SpecialColour
variable [Extra] {n : ℕ} [NeZero n] {β : ℝ} {P : Measure (Cell → SU n)}

omit [Extra] in
/-- Every element of the centre of SU(n) is a power of exp(2πi/n). -/
theorem centre_powers {z : SU n} (hz : z ∈ Subgroup.center (SU n)) : ∃ k : ℕ, z = centre n^k := by
  obtain ⟨w,hw⟩ := irreducible z.1 (fun g => congrArg Subtype.val
    (Subgroup.mem_center_iff.mp hz g)) (NeZero.pos n)
  have d := (Matrix.mem_specialUnitaryGroup_iff.mp z.2).2
  rw [hw,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at d
  obtain ⟨k,_,hk⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one d
  refine ⟨k,Subtype.ext ?_⟩
  rw [hw,← hk]
  change _ = (Complex.exp (2*Real.pi*Complex.I/n) • (1 : Mat n))^k
  rw [smul_pow,one_pow]

omit [Extra] [NeZero n] in
theorem defining_inj : Function.Injective (defining n).ρ := fun _ _ h => Subtype.ext h

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  [Nonempty J] {S : Colour (SU n) I} {S' : Colour (SU n) J}
  (h : Limit (defining n) (haar n) β P) (hb : 0 < β)
include h hb

/-- **The string tensions of SU(n) depend only on the N-ality, at every β > 0**, for d ≥ 3 and the
action of the defining representation: two representations in which the central element exp(2πi/n)
acts as the same scalar c have the same string tension. -/
theorem special_tension {c : ℂ} (hS : S.ρ (centre n) = c • 1) (hS' : S'.ρ (centre n) = c • 1) :
    tension S P = tension S' P :=
  h.centre_tension hb defining_inj fun z hz => by
    obtain ⟨k,rfl⟩ := centre_powers hz
    exact ⟨c^k,by rw [map_pow,hS,smul_pow,one_pow],by rw [map_pow,hS',smul_pow,one_pow]⟩

/-- **Representations of SU(n) with N-ality zero have string tension zero, at every β > 0.** -/
theorem special_zero (hS : S.ρ (centre n) = 1) : tension S P = 0 :=
  h.centre_zero hb defining_inj fun z hz => by
    obtain ⟨k,rfl⟩ := centre_powers hz
    rw [map_pow,hS,one_pow]

end

end
end Theory.WilsonScreening
