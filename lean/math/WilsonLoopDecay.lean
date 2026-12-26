import math.WilsonTower
import math.WilsonLoopBound

/-!
# Exponential decay of Wilson loops in the length of one side

The setting is that of `math.WilsonLoopBound`. The moves of the time links of every step j < T
turn the r × T loop by the same factor. Let J j bound the second derivative of the action of the
step j, in the units N/β and pointwise, by a function of the spatial links. Then the tower of
`math.WilsonTower` gives (`decay_of`), with κ = C/N and l = N²/β,

  W² ≤ E ∏ j, J j / (J j + κ l).

If only the links of the loop itself move, J j = 2(d-1). This is the perimeter law
W² ≤ (1 + κ l/(2(d-1)))⁻ᵀ, in every dimension d ≥ 3, for all β and all loops (`decay`).
-/

set_option autoImplicit false

namespace Theory.WilsonLoopDecay
open Filter Topology MeasureTheory Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite
open Theory.WilsonVacuum Theory.WilsonFrobenius Theory.WilsonCharge Theory.WilsonStrongCoupling
open Theory.WilsonTension Theory.WilsonGenerators Theory.WilsonScore Theory.WilsonResponse
open Theory.WilsonLoopBound Theory.WilsonTower
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix
noncomputable section

/-! ## Second derivatives in two directions -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}

/-- The second derivative of the action of the plaquettes in B, as a bilinear form in the
velocities. -/
def form (R : Colour G N) (V : (Cell → G) → (Axis → ℤ) → G) (a : (Axis → ℤ) → ℝ)
    (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) :
    Matrix N N ℂ →ₗ[ℝ] Matrix N N ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y Z => -∑ p ∈ B, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) Y
    (bracket (a p.1) (a (p.1 + unit p.2.val.2)) Z (R.ρ (upper V p x))) *
      R.ρ (lower V p x)).trace.re)
    (fun Y Y' Z => by
      simp only [bracket,add_mul,mul_add,sub_mul,mul_sub,smul_add,smul_sub,Matrix.trace_add,
        Matrix.trace_sub,Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      ring)
    (fun c Y Z => by
      rw [smul_eq_mul,mul_neg,Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      simp only [bracket,sub_mul,mul_sub,smul_sub,smul_mul_assoc,mul_smul_comm,Matrix.trace_sub,
        Matrix.trace_smul,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul]
      ring)
    (fun Y Z Z' => by
      simp only [bracket,add_mul,mul_add,sub_mul,mul_sub,smul_add,smul_sub,Matrix.trace_add,
        Matrix.trace_sub,Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      ring)
    (fun c Y Z => by
      rw [smul_eq_mul,mul_neg,Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      simp only [bracket,sub_mul,mul_sub,smul_sub,smul_mul_assoc,mul_smul_comm,Matrix.trace_sub,
        Matrix.trace_smul,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul]
      ring)

theorem form_apply (V : (Cell → G) → (Axis → ℤ) → G) (a : (Axis → ℤ) → ℝ)
    (B : Finset ((Axis → ℤ) × Plane)) (x : Cell → G) (Y Z : Matrix N N ℂ) :
    form R V a B x Y Z = -∑ p ∈ B, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) Y
      (bracket (a p.1) (a (p.1 + unit p.2.val.2)) Z (R.ρ (upper V p x))) *
        R.ρ (lower V p x)).trace.re := rfl

variable (g : Generators R K C) {β : ℝ} {V : (Cell → G) → (Axis → ℤ) → G}
  {a : (Axis → ℤ) → ℝ} {S : Finset Cell} {B : Finset ((Axis → ℤ) × Plane)} {j : ℕ}

/-- The derivative of the score of the generator l along the flow of the generator k. -/
theorem push_cross (F : Frames j V) (s : Support j a S) (st : ∀ p ∈ B, Stands j p) (k l : K)
    (x : Cell → G) : HasDerivAt (fun t => push g β V a B l (nudge (g.flow k) V a S t x))
      (β / Fintype.card N * form R V a B x (g.X k) (g.X l)) 0 := by
  have e (t : ℝ) : push g β V a B l (nudge (g.flow k) V a S t x) = -(β / Fintype.card N) *
      ∑ p ∈ B, (bracket (a p.1) (a (p.1 + unit p.2.val.2)) (g.X l) (R.ρ (upper V p x)) *
        R.ρ (g.flow k (t * -a (p.1 + unit p.2.val.2)) * lower V p x *
          g.flow k (t * a p.1))).trace.re := by
    unfold push
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    rw [upper_nudge F s le_rfl (st p hp),lower_nudge F s (g.zero k) (g.neg k) (st p hp)]
  simp only [e]
  refine ((HasDerivAt.fun_sum (u := B) fun p _ => g.pair_deriv k (a p.1)
    (a (p.1 + unit p.2.val.2)) _ (lower V p x)).const_mul _).congr_deriv ?_
  rw [form_apply,mul_neg,neg_mul]

variable [IsTopologicalGroup G]

theorem form_cont (F : Frames j V) (Y Z : Matrix N N ℂ) :
    Continuous fun x => form R V a B x Y Z := by
  have c := R.cont
  simp only [form_apply]
  exact (continuous_finsetSum _ fun p _ => trace_cont
    ((bracket_cont (bracket_cont (c.comp (upper_cont F p)) _ _ _) _ _ _).mul
      (c.comp (lower_cont F p)))).neg

end

/-! ## One plaquette -/

section
variable {G N : Type} [Group G] [TopologicalSpace G] [Fintype N] [DecidableEq N]
  {R : Colour G N}

/-- The second derivative of one plaquette in a skew direction. The last term is the failure of
the frames to be parallel. -/
theorem bracket_skew {Y : Matrix N N ℂ} (hY : Yᴴ = -Y) (a b : ℝ) (A B : G) :
    -(bracket a b Y (bracket a b Y (R.ρ A)) * R.ρ B).trace.re ≤
      ‖bracket a b Y (R.ρ A)‖^2 + 2 * |a * b| * ‖Y * R.ρ A - R.ρ A * Y‖ * ‖Y‖ := by
  set u := R.ρ A with hu
  set E := bracket a b Y u with hE
  set U := R.ρ (A * B) with hU
  have uu : uᴴ * u = 1 := star_mul_self R A
  have vv : u * uᴴ = 1 := mul_star_self R A
  have UB : u * R.ρ B = U := by rw [hu,hU,map_mul]
  have wU : R.ρ B = uᴴ * U := by rw [← UB,← Matrix.mul_assoc,uu,Matrix.one_mul]
  let D := E * uᴴ
  let Z := (Y * u - u * Y) * uᴴ
  have nD : ‖D‖ = ‖E‖ := norm_star R A E
  have nZ : ‖Z‖ = ‖Y * u - u * Y‖ := norm_star R A _
  have ED : E = D * u := by rw [Matrix.mul_assoc,uu,Matrix.mul_one]
  have eZ : Z = Y - u * Y * uᴴ := by
    simp only [Z,sub_mul,Matrix.mul_assoc,vv,Matrix.mul_one]
  have eD : D = a • Y - b • (u * Y * uᴴ) := by
    simp only [D,hE,bracket,sub_mul,smul_mul_assoc,Matrix.mul_assoc,vv,Matrix.mul_one]
  have sD : Dᴴ = -D := by
    rw [eD]
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hY,star_trivial,neg_mul,mul_neg,smul_neg,Matrix.mul_assoc]
    abel
  have bY : b • (u * Y) = a • (Y * u) - E := by
    rw [hE,bracket]
    abel
  -- the second derivative in terms of D
  have key : bracket a b Y E * R.ρ B = D * (D * U) + a • ((Y * D - D * Y) * U) := by
    have t : b • (E * Y) = a • (D * (Y * u)) - D * E := by
      rw [ED,Matrix.mul_assoc,← mul_smul_comm,bY,mul_sub,mul_smul_comm,← ED]
    rw [bracket,t,wU]
    have p : Y * E * (uᴴ * U) = Y * D * U := by
      simp only [D,Matrix.mul_assoc]
    have q : D * (Y * u) * (uᴴ * U) = D * Y * U := by
      have : u * (uᴴ * U) = U := by rw [← Matrix.mul_assoc,vv,Matrix.one_mul]
      simp only [Matrix.mul_assoc,this]
    have r : D * E * (uᴴ * U) = D * (D * U) := by
      simp only [D,Matrix.mul_assoc]
    rw [sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,p,q,r,sub_mul,smul_sub]
    abel
  have com : Y * D - D * Y = b • (Y * Z - Z * Y) := by
    rw [eD,eZ]
    simp only [mul_sub,sub_mul,smul_sub,mul_smul_comm,smul_mul_assoc]
    abel
  have sY : (Y * (Z * U)).trace.re = -⟪Y,Z * U⟫_ℝ := by
    rw [inner_def,hY,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,neg_neg]
  have sZ : (Z * Y * U).trace.re = -⟪Y,U * Z⟫_ℝ := by
    rw [inner_def,hY,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,neg_neg,Matrix.mul_assoc,
      Matrix.trace_mul_comm Z,Matrix.mul_assoc]
  have tr : -(bracket a b Y E * R.ρ B).trace.re =
      ⟪D,D * U⟫_ℝ + a * b * (⟪Y,Z * U⟫_ℝ - ⟪Y,U * Z⟫_ℝ) := by
    rw [key,com,smul_mul_assoc,smul_smul,sub_mul,Matrix.trace_add,Matrix.trace_smul,
      Matrix.trace_sub,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,Complex.sub_re,
      Matrix.mul_assoc Y,sY,sZ,inner_def D,sD,neg_mul,Matrix.trace_neg,Complex.neg_re]
    ring
  have s1 : ⟪D,D * U⟫_ℝ ≤ ‖D‖^2 := by
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [hU,norm_right,sq]
  have s2 : |⟪Y,Z * U⟫_ℝ - ⟪Y,U * Z⟫_ℝ| ≤ 2 * (‖Z‖ * ‖Y‖) := by
    have p := abs_real_inner_le_norm Y (Z * U)
    have q := abs_real_inner_le_norm Y (U * Z)
    rw [hU,norm_right] at p
    rw [hU,norm_left] at q
    have r := abs_sub ⟪Y,Z * U⟫_ℝ ⟪Y,U * Z⟫_ℝ
    rw [← hU] at p q
    linarith only [p,q,r]
  have s3 : a * b * (⟪Y,Z * U⟫_ℝ - ⟪Y,U * Z⟫_ℝ) ≤ |a * b| * (2 * (‖Z‖ * ‖Y‖)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left s2 (abs_nonneg _)
  rw [tr]
  rw [nD] at s1
  rw [nZ] at s3
  linarith only [s1,s3]

/-- The case in which only one of the two links moves. -/
theorem bracket_one {Y : Matrix N N ℂ} (hY : Yᴴ = -Y) {a b : ℝ} (h : a = 0 ∨ b = 0) (A B : G) :
    -(bracket a b Y (bracket a b Y (R.ρ A)) * R.ρ B).trace.re ≤ (a - b)^2 * ‖Y‖^2 := by
  have k := bracket_skew (R := R) hY a b A B
  have z : a * b = 0 := mul_eq_zero.mpr h
  have n : ‖bracket a b Y (R.ρ A)‖^2 = (a - b)^2 * ‖Y‖^2 := by
    rcases h with rfl | rfl
    · rw [bracket,zero_smul,zero_sub,norm_neg,norm_smul,norm_left,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    rw [bracket,zero_smul,sub_zero,norm_smul,norm_right,mul_pow,Real.norm_eq_abs,sq_abs,sub_zero]
  rw [z,abs_zero,mul_zero,zero_mul,zero_mul,add_zero,n] at k
  exact k

end

/-! ## The decay of the loop -/

section
variable [Extra]
variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype N]
  [DecidableEq N] [Nonempty N] {R : Colour G N} {K : Type} [Fintype K] {C : ℝ}
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} {P : Measure (Cell → G)}

/-- **Exponential decay of the mean loop.** -/
theorem decay_of (g : Generators R K C) (h : Limit R ν β P) (hb : 0 < β) (hC : 0 ≤ C) {r T : ℕ}
    {V : ℕ → (Cell → G) → (Axis → ℤ) → G} {a : ℕ → (Axis → ℤ) → ℝ} {S : ℕ → Finset Cell}
    {B : ℕ → Finset ((Axis → ℤ) × Plane)} (F : ∀ j < T, Frames j (V j))
    (s : ∀ j < T, Support j (a j) (S j)) (hB : ∀ j < T, ∀ e ∈ S j, around unit e ⊆ B j)
    (st : ∀ j < T, ∀ p ∈ B j, Stands j p) (t : ∀ j < T, Turns r T j (V j) (a j))
    {J : ℕ → (Cell → G) → ℝ} (cJ : ∀ j < T, Continuous (J j)) (J0 : ∀ j < T, ∀ x, 0 < J j x)
    (space : ∀ j < T, ∀ x x' : Cell → G, (∀ e : Cell, e.2 ≠ 0 → x e = x' e) → J j x = J j x')
    (hJ : ∀ j < T, ∀ x, ∀ Y : Matrix N N ℂ, Yᴴ = -Y →
      form R (V j) (a j) (B j) x Y Y ≤ J j x * ‖Y‖^2) :
    mean R P r T^2 ≤ ∫ x, ∏ j ∈ Finset.range T,
      J j x / (J j x + C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β)) ∂P := by
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cR := R.cont
  have cr := ring_cont (G := G) r T
  have q0 : 0 < β / Fintype.card N := div_pos hb n0
  have tr : ∫ x, (R.ρ (ring r T x)).trace.re ∂P = Fintype.card N * mean R P r T := by
    have e (x : Cell → G) : (R.ρ (ring r T x)).trace.re =
        Fintype.card N * R.trace (loop 0 1 0 r T x) := by
      rw [← ring_trace,Colour.trace]
      field_simp
    simp only [e]
    rw [integral_const_mul]
    rfl
  have tower : Tower g P T (fun j k => nudge (g.flow k) (V j) (a j) (S j))
      (fun j k => push g β (V j) (a j) (B j) k)
      (fun j k l x => β / Fintype.card N * form R (V j) (a j) (B j) x (g.X k) (g.X l))
      (fun j x => β / Fintype.card N * J j x) (fun x => R.ρ (ring r T x)) :=
    { score := fun j hj k => nudge_score g h (F j hj) (s j hj) (hB j hj) (st j hj) k
      cross_cont := fun j hj k l => continuous_const.mul (form_cont (F j hj) _ _)
      cross := fun j hj k l x => push_cross g (F j hj) (s j hj) (st j hj) k l x
      later := fun i hi j hj k l t x =>
        push_later g (F i hi) (s j (hj.trans hi)) (st i hi) hj _ l t x
      J_cont := fun j hj => continuous_const.mul (cJ j hj)
      J_pos := fun j hj x => mul_pos q0 (J0 j hj x)
      J_still := fun i hi j hj k t x => congrArg _ (space i hi _ _ fun e he =>
        nudge_off (s j hj) t x fun z => absurd z he)
      bound := fun j hj x Z => by
        have k := weight_sum g Z (form R (V j) (a j) (B j) x) (J0 j hj x).le (hJ j hj x)
        refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left k q0.le).trans_eq ?_)
        · simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        ring
      cont := cR.comp cr
      norm := fun x => (norm_sq R _).le
      turn := fun j hj k x => by
        simp only [ring_nudge (s j hj) (g.zero k) (t j hj),map_mul]
        exact (g.deriv k).const_mul _ }
  have main := tower.tower_bound hC
  rw [tr,mul_pow] at main
  have e (x : Cell → G) (j : ℕ) : β / Fintype.card N * J j x / (β / Fintype.card N * J j x + C) =
      J j x / (J j x + C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β)) := by
    have : β / Fintype.card N * J j x + C = β / Fintype.card N *
        (J j x + C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β)) := by
      field_simp
    rw [this,mul_div_mul_left _ _ q0.ne']
  simp only [e] at main
  exact le_of_mul_le_mul_left main (by positivity)

/-- **The perimeter law**, in every dimension d ≥ 3, for all β > 0 and all loops. -/
theorem decay (g : Generators R K C) (hC : 0 ≤ C) (h : Limit R ν β P) (hb : 0 < β) {r : ℕ}
    (hr : 1 ≤ r) (T : ℕ) :
    mean R P r T^2 * (1 + C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) /
      (2 * (Extra.D + 2)))^T ≤ 1 := by
  classical
  have := h.prob
  have n0 : 0 < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have k0 : 0 ≤ C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β) := by positivity
  set κ := C / Fintype.card N * ((Fintype.card N : ℝ)^2 / β)
  have d0 : (0:ℝ) < 2 * (Extra.D + 2) := by positivity
  let a (j : ℕ) (y : Axis → ℤ) : ℝ := if y = j • unit 0 then 1 else 0
  have k := decay_of g h hb hC (r := r) (T := T)
    (V := fun j x _ => (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹) (a := a)
    (S := fun j => {(j • unit 0,(0:Axis))}) (B := fun j => around unit (j • unit 0,(0:Axis)))
    (J := fun _ _ => 2 * (Extra.D + 2)) (fun j _ => rest_frames T j) (fun j _ => ⟨fun e he => by
      rw [Finset.mem_singleton.mp he]
      exact ⟨rfl,tick_self j⟩,fun y _ ne => ite_eq_right fun e => ne (by rw [e]; simp)⟩)
    (fun j _ e he => by rw [Finset.mem_singleton.mp he])
    (fun j _ p hp => (around_stands (tick_self j) hp).1) (fun j hj => ⟨hj,fun _ => rfl,
      ite_eq_left rfl,ite_eq_right fun e => by
        have := congrFun e 1
        rw [Pi.add_apply,tick_ne j axis10,add_zero] at this
        simp [unit] at this
        omega⟩) (fun _ _ => continuous_const) (fun _ _ _ => d0) (fun _ _ _ _ _ => rfl)
      fun j _ x Y hY => ?_
  · simp only [Finset.prod_const,Finset.card_range,integral_const,probReal_univ,one_smul] at k
    have e : 1 + κ / (2 * (Extra.D + 2)) = (2 * (Extra.D + 2) / (2 * (Extra.D + 2) + κ))⁻¹ := by
      field_simp
    rw [e,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (pow_pos (by positivity) T)).mpr k
  have y0 := sq_nonneg ‖Y‖
  have each : ∀ p ∈ around unit (j • unit 0,(0:Axis)),
      -(bracket (a j p.1) (a j (p.1 + unit p.2.val.2)) Y
        (bracket (a j p.1) (a j (p.1 + unit p.2.val.2)) Y
          (R.ρ (upper (fun x _ => (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹) p x))) *
        R.ρ (lower (fun x _ => (path 0 ((j+1) • unit 0) (T - (j+1)) x)⁻¹) p x)).trace.re ≤
          ‖Y‖^2 := by
    intro p hp
    obtain ⟨st,e⟩ := around_stands (tick_self j) hp
    have ne : p.1 + unit p.2.val.2 ≠ p.1 := fun z => unit_ne _ (add_eq_left.mp z)
    have q : (a j p.1 = 0 ∨ a j (p.1 + unit p.2.val.2) = 0) ∧
        (a j p.1 - a j (p.1 + unit p.2.val.2))^2 = 1 := by
      rcases e with e | e
      · have u : a j p.1 = 1 := ite_eq_left e
        have v : a j (p.1 + unit p.2.val.2) = 0 := ite_eq_right fun z => ne (z.trans e.symm)
        rw [u,v]
        norm_num
      have u : a j p.1 = 0 := ite_eq_right fun z => ne (e.trans z.symm)
      have v : a j (p.1 + unit p.2.val.2) = 1 := ite_eq_left e
      rw [u,v]
      norm_num
    refine (bracket_one hY q.1 _ _).trans_eq ?_
    rw [q.2,one_mul]
  rw [form_apply,← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ y0
  exact_mod_cast around_time (j • unit 0)

end
end
end Theory.WilsonLoopDecay
