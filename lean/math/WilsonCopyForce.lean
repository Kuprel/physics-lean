import math.WilsonCopyGrowth
import math.WilsonForce
import math.WilsonTour
import math.WilsonCentreTension

/-!
# The string tension for a product of slots and the overlap of a loom

Let the action contain the faithful representation ρ, and let S(g) = J₀(ρ(g)) ⋯ J_{m-1}(ρ(g)). The
decay of the string of S (`Limit.cable_decay`), the one-step inequality with noise in the copies
(`Limit.copy_chain`) and the growth of the noisy transport (`Loom.copy_grow`) improve every bound of
the transport of a loom (`Loom.cable_improve`). As in `math.WilsonForce` this gives σ_S r ≤ 4 δ for
the defect δ of the loom, if the transport almost keeps a trial state (`Loom.cable_le`).

The trial state of `math.WilsonTour` can be used, since 1 - Re tr S(g) ≤ m² (1 - Re tr ρ(g)) for the
normalized traces (`cable_trace`).
-/

set_option autoImplicit false

namespace Theory.WilsonCopies
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonInfinite
open Theory.WilsonLocal hiding moved
open Theory.WilsonVacuum hiding Half
open Theory.WilsonAxial Theory.WilsonFrobenius Theory.WilsonCloud Theory.WilsonFrames
open Theory.WilsonWords Theory.WilsonRail Theory.WilsonPathStep Theory.WilsonLoom
open Theory.WilsonCharge Theory.WilsonTension Theory.WilsonStrongCoupling Theory.WilsonFar
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
noncomputable section

/-! ## The trace of S -/

section
variable {G N I : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N] [Nonempty N]
  [Fintype I] [DecidableEq I] [Nonempty I] {m : ℕ} {J : Fin m → Slot N I} {R : Colour G N}
  {S : Colour G I}

theorem slots_dist (R : Colour G N) (g : G) (L : List (Slot N I)) :
    ‖(L.map fun K => K (R.ρ g)).prod - 1‖ ≤ L.length * √(2*Fintype.card I*(1 - R.trace g)) := by
  induction L with
  | nil => simp
  | cons K L ih =>
    let B := (L.map fun K => K (R.ρ g)).prod
    have a : ‖K (R.ρ g) - 1‖ = √(2*Fintype.card I*(1 - R.trace g)) := by
      have m0 : (0:ℝ) < 2*Fintype.card I :=
        mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos)
      have q := cost_norm (hold K R) g 1
      rw [inv_one,mul_one,hold_trace,map_one,hold_apply,eq_div_iff m0.ne'] at q
      rw [mul_comm,q,Real.sqrt_sq (norm_nonneg _)]
    have e : K (R.ρ g) * B - 1 = K (R.ρ g) * (B - 1) + (K (R.ρ g) - 1) := by
      rw [mul_sub,mul_one]
      abel
    have n : ‖K (R.ρ g) * (B - 1)‖ = ‖B - 1‖ := norm_left (hold K R) g _
    rw [List.map_cons,List.prod_cons,List.length_cons]
    change ‖K (R.ρ g) * B - 1‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [n,a]
    push_cast
    linarith only [ih]

theorem trace_most (R : Colour G N) (g : G) : R.trace g ≤ 1 := by
  have q := cost_norm R g 1
  rw [inv_one,mul_one] at q
  have : 0 ≤ ‖R.ρ g - R.ρ 1‖^2 / (2 * Fintype.card N) := by positivity
  linarith only [q,this]

/-- **The loss of the trace of S is at most m² times that of ρ.** -/
theorem cable_trace (c : Cabled J R S) (g : G) : 1 - S.trace g ≤ (m:ℝ)^2 * (1 - R.trace g) := by
  have m0 : (0:ℝ) < 2*Fintype.card I := mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have t : 0 ≤ 1 - R.trace g := sub_nonneg.mpr (trace_most R g)
  have q := cost_norm S g 1
  rw [inv_one,mul_one,map_one] at q
  have d := slots_dist (I := I) R g (List.ofFn J)
  have e : (List.ofFn J).map (fun K => K (R.ρ g)) = List.ofFn fun j => J j (R.ρ g) := by
    rw [List.map_ofFn]
    rfl
  rw [e,← c,List.length_ofFn] at d
  have s := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg m0.le t)] at s
  rw [q,div_le_iff₀ m0]
  linarith only [s]

end

section
variable [Extra] {G Λ Ω N I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ}
  {P : Measure (Cell → G)} [Fintype Λ] [DecidableEq Λ] [Fintype Ω]
  {r : ℕ} (T : Loom G Λ Ω r) {m : ℕ} {J : Fin m → Slot N I} {R : Colour G N}
  {S : Colour G I} {a : ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
/-- The limit for ρ is a limit for the representation J ∘ ρ in the larger space. -/
theorem _root_.Theory.WilsonVacuum.Limit.wide (l : Limit R ν β P) (K : Slot N I) :
    Limit (hold K R) ν β P := l.recolour (hold_trace K R)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Nonempty N] [Nonempty I] in
/-- Functions of the matrices of S are functions of the matrices of ρ. -/
theorem Cabled.pair (c : Cabled J R S) {E : Type} [NormedAddCommGroup E] {ψ : (Cell → G) → E}
    (h : Pair S E ψ) : Pair R E ψ := by
  obtain ⟨K,hK,t⟩ := h
  exact ⟨K,hK,t.cont,fun x y s => t.fiber x y fun e he => c.fiber (s e he)⟩

/-! ## The decay of the string of S -/

omit [Nonempty I] in
theorem _root_.Theory.WilsonVacuum.Limit.cable_square (l : Limit R ν β P) (hb : 0 < β) (M : ℕ) :
    ∫ z, ‖ofMat (stack (T.sheet S) r M z)‖^2 ∂P.map axial =
      ∫ z, ‖ofMat (stack (T.base S) r M z)‖^2 ∂P.map axial := by
  have c1 : Continuous fun z : Cell → G => ‖ofMat (stack (T.sheet S) r M z)‖^2 :=
    (ofMat_cont.comp (stack_cont (T.sheet_cont S) r M)).norm.pow 2
  obtain ⟨E,hE,u⟩ := stack_late (T.sheet_late S) r M
  have a := l.fold_swap hb.le (S := E) hE (q := fun x _ => ‖ofMat (stack (T.sheet S) r M x)‖^2)
    (c1.comp continuous_fst) (fun x x' _ _ s _ => by dsimp only; rw [u x x' s])
  simp only [T.sheet_down] at a
  exact a

/-- The decay of one part. The two ends of the string cost a factor exp(σ/2). -/
theorem _root_.Theory.WilsonVacuum.Limit.cable_part (l : Limit R ν β P)
    (inj : Function.Injective R.ρ) (c : Cabled J R S) (hb : 0 < β) {M : ℕ} (hM : 1 ≤ M*r)
    (h k : Λ) :
    ∫ z, ⟪part h k (ofMat (stack (T.base S) r M z)),
      part h k (ofMat (stack (T.base S) r M (shift (unit 0) z)))⟫_ℝ ∂P.map axial ≤
        Real.exp (-(tension S P * ((M*r : ℕ) - 1/2))) *
          ∫ z, ‖part h k (ofMat (stack (T.base S) r M z))‖^2 ∂P.map axial := by
  have q := T.charged S M h k
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM)
  have d := l.charge_decay hb q (T := n) (c := Real.exp (-(tension S P * ((M*r : ℕ) - 1/2))))
    (K := 1) (fun x y s => congrArg (cut h k) (T.stack_uses S M fun e he => c.fiber (s e he)))
    (fun e he => by
      obtain ⟨_,_,a,b⟩ := T.strip_flat M e he
      rw [hn] at b
      push_cast at b
      exact ⟨a,by omega⟩) (T.side h) (by
      rw [Pi.add_apply,T.side,ahead_side,zero_add,hn]
      push_cast
      ring) (Real.exp_pos _).le zero_le_one (Eventually.of_forall fun i => by
        refine (l.colour_area hb inj S (2*n+1) (2*i)).trans_eq ?_
        rw [one_mul,← pow_mul,← Real.exp_natCast_mul,hn]
        congr 1
        push_cast
        ring)
  obtain ⟨e1,e2⟩ := corr_axial q P
  rw [e1,e2] at d
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_)) d
  exact real_inner_comm _ _

/-- **The decay of a product of looms for S.** -/
theorem _root_.Theory.WilsonVacuum.Limit.cable_decay (l : Limit R ν β P)
    (inj : Function.Injective R.ρ) (c : Cabled J R S) (hb : 0 < β) (hr : 1 ≤ r) {M : ℕ}
    (hM : 0 < M) :
    ∫ z, ⟪ofMat (stack (T.sheet S) r M (fold z)),ofMat (stack (T.sheet S) r M z)⟫_ℝ
      ∂P.map axial ≤ Real.exp (-(tension S P * ((M*r : ℕ) - 1/2))) *
        ∫ z, ‖ofMat (stack (T.sheet S) r M z)‖^2 ∂P.map axial := by
  have := l.prob
  have := l.axial_prob
  rw [l.cable_square T (S := S) hb]
  have c0 := stack_cont (T.base_cont S) r M
  have cu : Continuous fun z : Cell → G => stack (T.base S) r M (shift (unit 0) z) :=
    c0.comp (shift_cont _)
  have pc (h k : Λ) := part_cont (N := I) h k
  have i1 (h k : Λ) : Integrable (fun z => ⟪part h k (ofMat (stack (T.base S) r M z)),
      part h k (ofMat (stack (T.base S) r M (shift (unit 0) z)))⟫_ℝ) (P.map axial) :=
    cont_int (((pc h k).comp (ofMat_cont.comp c0)).inner ((pc h k).comp (ofMat_cont.comp cu)))
  have i2 (h k : Λ) : Integrable (fun z => ‖part h k (ofMat (stack (T.base S) r M z))‖^2)
      (P.map axial) := cont_int (((pc h k).comp (ofMat_cont.comp c0)).norm.pow 2)
  simp only [T.sheet_down]
  simp only [T.sheet_up,inner_parts,norm_parts]
  rw [integral_finsetSum _ fun h _ => integrable_finsetSum _ fun k _ => i1 h k,
    integral_finsetSum _ fun h _ => integrable_finsetSum _ fun k _ => i2 h k,Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [integral_finsetSum _ fun k _ => i1 h k,integral_finsetSum _ fun k _ => i2 h k,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => l.cable_part T inj c hb (Nat.mul_pos hM hr) h k

/-! ## The iteration -/

section
variable [IsProbabilityMeasure P]

omit [Nonempty I] in
/-- The one-step inequality for the product of looms for S. -/
theorem Loom.cable_chain (l : Limit R ν β P) (c : Cabled J R S) (hm : 0 < m) (hβ : 0 < β)
    (hb : 0 < β / (Fintype.card N * m)) (M : ℕ) :
    2 * ∫ z, ‖ofMat (stack (T.sheet S) r M z)‖^2 ∂P.map axial ≤
      pr P (Frob (Λ × I)) (unity G (Λ × I)) (((Loom.heave T J R hb)^M) (unity G (Λ × I))) +
        ∫ z, ⟪ofMat (stack (T.sheet S) r M (fold z)),ofMat (stack (T.sheet S) r M z)⟫_ℝ
          ∂P.map axial := by
  have k := l.copy_chain hβ hm hb (Loom.spot_even T m) (Loom.spot_copy_flat T)
    (Loom.copy_mild T J) (Loom.copy_lines T J) M
  simp only [Loom.copy_look T c] at k
  exact k

variable [Nonempty Λ] [Nonempty Ω]

/-- **The noise and the string of S improve every bound of the transport.** -/
theorem Loom.cable_improve (l : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hβ : 0 < β) (hr : 1 ≤ r) (ha : 0 < a)
    (e : (1 + 2*Fintype.card N/(β/(Fintype.card N*m)))^m = 1 + 2*Fintype.card N/a)
    {s δ : ℝ} (hs : 3/4 ≤ s) (δ0 : 0 ≤ δ) (hδ : T.defect N a ≤ δ) (δ1 : δ ≤ 1/100)
    (hc : ∀ h h' ω k k' ω', T.excess N a h h' ω k k' ω' ≤ 1/4)
    (con : ∀ ψ : C(Cell → G,Frob (Λ × I)), Pair R (Frob (Λ × I)) ψ →
      amp (pr P (Frob (Λ × I))) (T.pull S ψ) ≤ s * amp (pr P (Frob (Λ × I))) ψ)
    (ψ : C(Cell → G,Frob (Λ × I))) (hψ : Pair R (Frob (Λ × I)) ψ) :
    amp (pr P (Frob (Λ × I))) (T.pull S ψ) ≤
      Real.exp (-(tension S P * r)) * (s + 3*δ) * amp (pr P (Frob (Λ × I))) ψ := by
  have hb : 0 < β / (Fintype.card N * m) :=
    div_pos hβ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hm))
  have u := l.wide (J ⟨0,hm⟩)
  have one : Pair R (Frob (Λ × I)) (unity G (Λ × I)) := ⟨∅,by simp,Thru.const _⟩
  obtain ⟨K,K0,g⟩ := Loom.copy_grow T u c hb ha e hs δ0 hδ δ1 hc con one
  let A := amp (pr P (Frob (Λ × I))) (unity G (Λ × I))
  let q := s + 3*δ
  have A0 : 0 ≤ A := amp_nonneg _
  have q0 : 0 ≤ q := by change 0 ≤ s + 3*δ; linarith only [hs,δ0]
  have σ0 := l.colour_nonneg hβ inj S
  have pos : ∀ x ∈ Half (G := G) (Frob (Λ × I)), 0 ≤ pr P (Frob (Λ × I)) x x :=
    fun x hx => l.pr_pos hx
  have pw (M : ℕ) : ((Loom.heave T J R hb)^M) (unity G (Λ × I)) ∈ Half (Frob (Λ × I)) := by
    induction M with
    | zero => exact pair_half one
    | succ M ih =>
      rw [pow_succ']
      exact Loom.heave_half T hb ih
  have b {M : ℕ} (hM : 0 < M) :
      ∫ z, ⟪ofMat (stack (T.sheet S) r M (fold z)),ofMat (stack (T.sheet S) r M z)⟫_ℝ
        ∂P.map axial ≤ A * K * Real.exp (tension S P / 2) *
          (Real.exp (-(tension S P * r)) * q)^M := by
    have x := (le_abs_self _).trans (amp_pair l.pr_symm pos (pair_half one) (pw M))
    have y := x.trans (mul_le_mul_of_nonneg_left (g M) A0)
    have z := (Loom.cable_chain T l c hm hβ hb M).trans (add_le_add y le_rfl)
    have Mr : (1:ℝ) ≤ (M*r : ℕ) := Nat.one_le_cast.mpr (Nat.mul_pos hM hr)
    have t := squeeze z (l.cable_decay T inj c hβ hr hM) (integral_nonneg fun _ => sq_nonneg _)
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg σ0
        (by linarith only [Mr]))))
    refine t.trans_eq ?_
    have w : Real.exp (-(tension S P * ((M*r : ℕ) - 1/2))) =
        Real.exp (tension S P / 2) * Real.exp (-(tension S P * r))^M := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [w,mul_pow]
    change _ * (A * (K * q^M)) = _
    ring
  exact l.amp_sand hβ hr (T.sheet_cont S) (T.sheet_late S) (fun _ => rfl) (T.plain_ahead S)
    (T.plain_faces S) (by positivity) (mul_nonneg (Real.exp_pos _).le q0)
    ((eventually_ge_atTop 1).mono fun n hn => b (show 0 < 2*n by omega)) hψ

/-- **The string tension is bounded of S is bounded by the overlap of the routes.** -/
theorem Loom.cable_le (l : Limit R ν β P) (inj : Function.Injective R.ρ) (c : Cabled J R S)
    (hm : 0 < m) (hβ : 0 < β) (hr : 1 ≤ r) (ha : 0 < a)
    (e : (1 + 2*Fintype.card N/(β/(Fintype.card N*m)))^m = 1 + 2*Fintype.card N/a) {δ : ℝ}
    (δ0 : 0 ≤ δ) (hδ : T.defect N a ≤ δ) (δ1 : δ ≤ 1/100)
    (hc : ∀ h h' ω k k' ω', T.excess N a h h' ω k k' ω' ≤ 1/4)
    {v : C(Cell → G,Frob (Λ × I))} (hv : Pair R (Frob (Λ × I)) v)
    (pv : 0 < pr P (Frob (Λ × I)) v v)
    (en : 3/4 * pr P (Frob (Λ × I)) v v ≤ pr P (Frob (Λ × I)) v (T.pull S v)) :
    tension S P * r ≤ 4*δ := by
  have pos : ∀ x ∈ Half (G := G) (Frob (Λ × I)), 0 ≤ pr P (Frob (Λ × I)) x x :=
    fun x hx => l.pr_pos hx
  have floor (s : ℝ) (k : ∀ ψ : C(Cell → G,Frob (Λ × I)), Pair R (Frob (Λ × I)) ψ →
      amp (pr P (Frob (Λ × I))) (T.pull S ψ) ≤ s * amp (pr P (Frob (Λ × I))) ψ) : 3/4 ≤ s := by
    have q := (le_abs_self _).trans (amp_pair l.pr_symm pos (pair_half hv)
      (T.pull_half (R := S) (pair_half hv)))
    have b := mul_le_mul_of_nonneg_left (k v hv) (amp_nonneg (B := pr P (Frob (Λ × I))) v)
    have w := amp_sq pos (pair_half hv)
    refine le_of_mul_le_mul_right ?_ pv
    calc _ ≤ _ := en.trans (q.trans b)
      _ = s * amp (pr P (Frob (Λ × I))) v ^ 2 := by ring
      _ = _ := by rw [w]
  by_contra n
  have n := not_le.mp n
  let θ := Real.exp (-(tension S P * r)) * (1 + 4*δ)
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ < 1 := by
    have q : 1 + 4*δ < Real.exp (tension S P * r) :=
      lt_of_le_of_lt (by linarith only [Real.add_one_le_exp (4*δ)]) (Real.exp_lt_exp.mpr n)
    change Real.exp (-(tension S P * r)) * (1 + 4*δ) < 1
    rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
    exact q
  have claim (n : ℕ) : ∀ ψ : C(Cell → G,Frob (Λ × I)), Pair R (Frob (Λ × I)) ψ →
      amp (pr P (Frob (Λ × I))) (T.pull S ψ) ≤ θ^n * amp (pr P (Frob (Λ × I))) ψ := by
    induction n with
    | zero =>
      intro ψ h
      rw [pow_zero,one_mul]
      exact Loom.wide_amp T (l.wide (J ⟨0,hm⟩)) (pair_half h)
    | succ n ih =>
      intro ψ h
      have s := floor _ ih
      refine (Loom.cable_improve T l inj c hm hβ hr ha e s δ0 hδ δ1 hc ih ψ h).trans
        (mul_le_mul_of_nonneg_right ?_ (amp_nonneg _))
      have q : θ^n + 3*δ ≤ θ^n * (1 + 4*δ) := by nlinarith only [s,δ0]
      refine (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le).trans_eq ?_
      rw [pow_succ]
      change _ = θ^n * (Real.exp (-(tension S P * r)) * (1 + 4*δ))
      ring
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 3/4 by norm_num) θ1
  exact absurd (floor _ (claim m)) (not_le.mpr hm)

/-! ## The trial state -/

omit [IsTopologicalGroup G] [T2Space G] [Fintype Λ] [DecidableEq Λ] [Fintype Ω] [Nonempty Λ]
  [Nonempty Ω] in
/-- The mean of the trace of S for a ratio is large if the distance for ρ is small. -/
theorem cable_least (c : Cabled J R S) {F K : (Cell → G) → G} (cF : Continuous F)
    (cK : Continuous K) (ci : Continuous fun z => F z * (K z)⁻¹) {d : ℝ} (h : far R P F K ≤ d)
    (hd : (m:ℝ)^2 * d^2 ≤ Fintype.card N/2) :
    Least P (fun z => Fintype.card I * S.trace (F z * (K z)⁻¹)) (3/4*Fintype.card I) := by
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have i0 : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cn : Continuous fun z => ‖R.ρ (F z) - R.ρ (K z)‖^2 :=
    ((R.cont.comp cF).sub (R.cont.comp cK)).norm.pow 2
  have cS : Continuous fun z => Fintype.card I * S.trace (F z * (K z)⁻¹) :=
    continuous_const.mul (S.cont_trace.comp ci)
  refine ⟨cS,?_⟩
  let w : ℝ := Fintype.card I * ((m:ℝ)^2 / (2*Fintype.card N))
  have low (z : Cell → G) : Fintype.card I - w * ‖R.ρ (F z) - R.ρ (K z)‖^2 ≤
      Fintype.card I * S.trace (F z * (K z)⁻¹) := by
    have q := cable_trace c (F z * (K z)⁻¹)
    rw [cost_norm R] at q
    have := mul_le_mul_of_nonneg_left q i0.le
    have e : (Fintype.card I : ℝ) * ((m:ℝ)^2 * (‖R.ρ (F z) - R.ρ (K z)‖^2/(2*Fintype.card N))) =
        w * ‖R.ρ (F z) - R.ρ (K z)‖^2 := by change _ = _ * (_ / _) * _; ring
    rw [e] at this
    linarith only [this]
  have i : Integrable (fun z => w * ‖R.ρ (F z) - R.ρ (K z)‖^2) P :=
    cont_int (continuous_const.mul cn)
  refine le_trans ?_ (integral_mono ((integrable_const _).sub i) (cont_int cS) low)
  change _ ≤ ∫ z, ((Fintype.card I : ℝ) - w * ‖R.ρ (F z) - R.ρ (K z)‖^2) ∂P
  rw [integral_sub (integrable_const _) i,integral_const,probReal_univ,one_smul,integral_const_mul]
  have f0 : 0 ≤ far R P F K := Real.sqrt_nonneg _
  have s : ∫ z, ‖R.ρ (F z) - R.ρ (K z)‖^2 ∂P = far R P F K ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  rw [s]
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f0 h 2) (sq_nonneg (m:ℝ))
  have v : w * far R P F K ^ 2 ≤ Fintype.card I * (1/4) := by
    have e : w * far R P F K ^ 2 =
        Fintype.card I * (((m:ℝ)^2 * far R P F K ^ 2) / (2*Fintype.card N)) := by
      change _ * (_ / _) * _ = _
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ i0.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [q,hd]
  linarith only [v]

/-- **The transport for S almost keeps the trial state.** -/
theorem Loom.cable_energy {mast : Λ → List Step} (l : Limit R ν β P) (c : Cabled J R S)
    (hβ : 0 ≤ β) (hr : 1 ≤ r)
    (flat : Upright mast) {o : Axis → ℤ} (route : ∀ h, Route o (mast h) (T.site h)) {d : ℝ}
    (near : ∀ h k ω, far R P (T.tour mast h k ω) (path 1 o r) ≤ d)
    (hd : (m:ℝ)^2 * (2*d + √(2*Fintype.card N) * √(lack R P r r))^2 ≤ Fintype.card N/2) :
    0 < pr P (Frob (Λ × I)) (trial mast S) (trial mast S) ∧
      3/4 * pr P (Frob (Λ × I)) (trial mast S) (trial mast S) ≤
        pr P (Frob (Λ × I)) (trial mast S) (T.pull S (trial mast S)) := by
  have := l.axial_prob
  have n0 : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have m0 : 0 < (Fintype.card Λ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have w0 : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have self : pr P (Frob (Λ × I)) (trial mast S) (trial mast S) =
      (Fintype.card Λ : ℝ)^2 * Fintype.card I := by
    rw [pr_apply]
    simp only [trial_mirror flat,real_inner_self_eq_norm_sq,trial_norm]
    rw [integral_const,probReal_univ,one_smul]
  have s0 : 0 ≤ share Λ Ω * share Λ Ω := mul_self_nonneg _
  have base (h h' k k' : Λ) (ω ω' : Ω) := (cable_least c (P := P.map axial)
    (T.tour_cont (mast := mast) h k ω) ((T.tour_cont (mast := mast) h' k' ω').comp
      (shift_cont (unit 0))) ((T.tour_cont (mast := mast) h k ω).mul
        ((T.tour_cont (mast := mast) h' k' ω').comp (shift_cont (unit 0))).inv)
          (T.tour_far l hβ hr route near h h' k k' ω ω') hd).mul s0
  have all := (Least.sum fun h => Least.sum fun h' => Least.sum fun k => Least.sum fun k' =>
    Least.sum fun ω => Least.sum fun ω' => base h h' k k' ω ω').2
  rw [self]
  refine ⟨by positivity,?_⟩
  rw [pr_apply]
  simp only [trial_mirror flat,T.trial_inner]
  refine le_of_eq_of_le ?_ all
  rw [share]
  field_simp

end

end

end
end Theory.WilsonCopies
