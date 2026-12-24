import math.WilsonBumpChain

/-!
# The effect of a changed link: all levels

The recursion of `advance` is solved. The first difference of the lines of level J is at most
θ^J a U with a = ‖g - 1‖ and U = (1+a) ∏ (1 + C ζ_i), and the second difference is at most
(θ^J a)² + θ^J a² C U⁴ (a + ∑ θ^i ζ_i). Here ζ_i is the distance of the lines of level i near the changed
link from a flat field.
-/

set_option autoImplicit false

namespace Theory.WilsonBump
open Finset Theory.WilsonTransfer Theory.WilsonLocal Theory.WilsonInfinite Theory.WilsonVacuum
open Theory.WilsonCayley Theory.WilsonKnit Theory.WilsonMesh Theory.WilsonBend
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section

theorem tail_number {θ t a x U ζ Y Z c c₁ : ℝ} (θ3 : θ ≤ 1/3) (t0 : 0 ≤ t)
    (a0 : 0 ≤ a) (ax : a ≤ x) (U1 : 1 ≤ U) (ζ0 : 0 ≤ ζ) (Y0 : 0 ≤ Y) (c0 : 0 ≤ c)
    (hc : c + c^2 ≤ c₁) (h : Y + 3*c*U^4*(t*x) ≤ U^4*(c₁*(a+Z))) :
    Y + c*(ζ*Y + ζ*t*U^2 + t*U*(U*x) + t*a*U^3) + 3*c*(U*(1+c*ζ))^4*(θ*t*(x + c*ζ)) ≤
      (U*(1+c*ζ))^4*(c₁*(a + (Z + t*ζ))) := by
  have x0 := a0.trans ax
  have cz : 0 ≤ c * ζ := mul_nonneg c0 ζ0
  have U0 : 0 ≤ U := zero_le_one.trans U1
  have q1 : 1 ≤ 1 + c*ζ := by linarith only [cz]
  set V := U^4 with hV
  set V' := (U*(1+c*ζ))^4 with hV'
  have V1 : 1 ≤ V := one_le_pow₀ U1
  have V2 : U^2 ≤ V := pow_le_pow_right₀ U1 (by norm_num)
  have V3 : U^3 ≤ V := pow_le_pow_right₀ U1 (by norm_num)
  have e : V' = V * (1+c*ζ)^4 := mul_pow _ _ _
  have q4 : 1 + c*ζ ≤ (1+c*ζ)^4 := le_self_pow₀ q1 (by norm_num)
  have Vq : V * (1+c*ζ) ≤ V' := e ▸ mul_le_mul_of_nonneg_left q4 (zero_le_one.trans V1)
  have VV : V ≤ V' := (le_mul_of_one_le_right (zero_le_one.trans V1) q1).trans Vq
  have V0 : 0 ≤ V' := (zero_le_one.trans V1).trans VV
  let S := c₁*(a+Z) - 3*c*(t*x)
  have hS : Y ≤ V * S := by
    simp only [S]
    linarith only [h]
  have S0 : 0 ≤ S := nonneg_of_mul_nonneg_right (Y0.trans hS) (zero_lt_one.trans_le V1)
  have p1 : Y * (1 + c*ζ) ≤ V' * S :=
    calc Y * (1 + c*ζ) ≤ V * S * (1 + c*ζ) := mul_le_mul_of_nonneg_right hS (by linarith only [q1])
      _ = V * (1 + c*ζ) * S := by ring
      _ ≤ V' * S := mul_le_mul_of_nonneg_right Vq S0
  have p2 : ζ*t*U^2 ≤ ζ*t*V' := mul_le_mul_of_nonneg_left (V2.trans VV) (mul_nonneg ζ0 t0)
  have p3 : t*U*(U*x) ≤ t*x*V' := by
    have := mul_le_mul_of_nonneg_left (V2.trans VV) (mul_nonneg t0 x0)
    linarith only [this]
  have p4 : t*a*U^3 ≤ t*x*V' :=
    mul_le_mul (mul_le_mul_of_nonneg_left ax t0) (V3.trans VV) (by positivity) (mul_nonneg t0 x0)
  have p5 : 3*c*V'*(θ*t*(x + c*ζ)) ≤ c*V'*(t*(x + c*ζ)) := by
    have k : 0 ≤ c*V'*(t*(x + c*ζ)) := by positivity
    have := mul_le_mul_of_nonneg_right θ3 k
    linarith only [this]
  have p6 : (c + c^2)*(t*ζ) ≤ c₁*(t*ζ) := mul_le_mul_of_nonneg_right hc (mul_nonneg t0 ζ0)
  have p6' := mul_le_mul_of_nonneg_left p6 V0
  have p := mul_le_mul_of_nonneg_left (add_le_add (add_le_add p2 p3) p4) c0
  simp only [S] at p1
  linarith only [p1,p,p5,p6']

theorem second_step {θ t a x U ζ X Y c : ℝ} (θ0 : 0 ≤ θ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a0 : 0 ≤ a)
    (X0 : 0 ≤ X) (c0 : 0 ≤ c) (ζ0 : 0 ≤ ζ) (hU : 1+X ≤ U) (hX : X ≤ U*x) :
    θ*(t*a^2*Y) + c*θ*(ζ*(t*a^2*Y) + ζ*(t*a + t*a*X)^2 + (t*a + t*a*X)*(t*a*X) + (t*a + t*a*X)^3) ≤
      t*θ*a^2*(Y + c*(ζ*Y + ζ*t*U^2 + t*U*(U*x) + t*a*U^3)) := by
  have W0 : 0 ≤ 1+X := by linarith only [X0]
  have U0 := W0.trans hU
  have d1 : ζ*t*(1+X)^2 ≤ ζ*t*U^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ W0 hU 2) (mul_nonneg ζ0 t0)
  have d2 : t*((1+X)*X) ≤ t*(U*(U*x)) := mul_le_mul_of_nonneg_left (mul_le_mul hU hX X0 U0) t0
  have d3 : t*a*(1+X)^3 ≤ t*a*U^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ W0 hU 3) (mul_nonneg t0 a0)
  have d4 : t*(t*a*(1+X)^3) ≤ 1*(t*a*(1+X)^3) := mul_le_mul_of_nonneg_right t1 (by positivity)
  have sum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add d1 d2) (d4.trans ((one_mul _).trans_le d3)))
    (by positivity : 0 ≤ t*θ*a^2*c)
  linarith only [sum]

theorem step_nonneg {t a x U ζ X Y c : ℝ} (t0 : 0 ≤ t) (a0 : 0 ≤ a) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (c0 : 0 ≤ c) (ζ0 : 0 ≤ ζ) (x0 : 0 ≤ x) (U0 : 0 ≤ U) : 0 ≤ X + c*(ζ*(1+X)) ∧
      0 ≤ Y + c*(ζ*Y + ζ*t*U^2 + t*U*(U*x) + t*a*U^3) := by
  constructor <;> positivity

section
variable [Extra] {N : Type} [Fintype N] [DecidableEq N] {A : Finset Axis} {m : ℕ}

/-- The distance of the lines of level i near the site p from a flat field. -/
def unrest (A : Finset Axis) (m : ℕ) (p : Axis → ℤ) (τ u v w : Cell → Uni N) (i : ℕ) : ℝ :=
  rough A (9*m+4) (home m i p) (knits A m i τ) (follow A m u τ i) (follow A m v τ i) (follow A m w τ i)

theorem unrest_nonneg {p : Axis → ℤ} {τ u v w : Cell → Uni N} (i : ℕ) :
    0 ≤ unrest A m p τ u v w i := rough_nonneg

/-- The growth of the first difference. -/
def grow (C a : ℝ) (ζ : ℕ → ℝ) (j : ℕ) : ℝ := (1+a) * ∏ i ∈ range j, (1 + C*ζ i)

omit [Extra] in
theorem grow_succ (C a : ℝ) (ζ : ℕ → ℝ) (j : ℕ) : grow C a ζ (j+1) = grow C a ζ j * (1 + C*ζ j) := by
  rw [grow,prod_range_succ,grow,mul_assoc]

omit [Extra] in
theorem one_le_grow {C a : ℝ} {ζ : ℕ → ℝ} (C0 : 0 ≤ C) (a0 : 0 ≤ a) (ζ0 : ∀ i, 0 ≤ ζ i) (j : ℕ) :
    1 ≤ grow C a ζ j := by
  induction j with
  | zero => simpa [grow] using a0
  | succ j ih =>
    rw [grow_succ]
    exact one_le_mul_of_one_le_of_one_le ih (by linarith only [mul_nonneg C0 (ζ0 j)])

/-- The lines of level j form a change near one site, and its sizes satisfy the recursion. -/
theorem chain (A : Finset Axis) (N : Type) [Fintype N] [DecidableEq N] (hm : 1 ≤ m)
    (h2 : 2 ≤ A.card) : ∃ c : ℝ, 0 ≤ c ∧ ∀ {u v w τ : Cell → Uni N} {g : Uni N} {l : Cell}, l.2 ∈ A →
      (∀ c ∉ A, l.1 c = 0) → u l = τ l → v l = τ l * g → w l = τ l * g⁻¹ →
      (∀ e, e ≠ l → v e = u e ∧ w e = u e) → ∀ j, ∃ K r X Y, 0 ≤ X ∧ 0 ≤ Y ∧
        Bump A (home m j l.1) (regauge (comb (knits A m j τ) (home m j l.1)) (follow A m u τ j))
          (regauge (comb (knits A m j τ) (home m j l.1)) (follow A m v τ j))
          (regauge (comb (knits A m j τ) (home m j l.1)) (follow A m w τ j)) K r
          (ratio A m^j * ‖(g : Matrix N N ℂ) - 1‖) (ratio A m^j * ‖(g : Matrix N N ℂ) - 1‖ * X)
          (ratio A m^j * ‖(g : Matrix N N ℂ) - 1‖^2 * Y) ∧
        1 + X ≤ grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) j ∧
        X ≤ grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) j *
          (‖(g : Matrix N N ℂ) - 1‖ + c * ∑ i ∈ range j, unrest A m l.1 τ u v w i) ∧
        Y + 3*c*grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) j^4 * (ratio A m^j *
          (‖(g : Matrix N N ℂ) - 1‖ + c * ∑ i ∈ range j, unrest A m l.1 τ u v w i)) ≤
          grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) j^4 *
            ((4*c + c^2 + 2*√(Fintype.card N)) * (‖(g : Matrix N N ℂ) - 1‖ +
              ∑ i ∈ range j, ratio A m^i * unrest A m l.1 τ u v w i)) := by
  obtain ⟨C,C0,adv⟩ := advance (m := m) A N hm (B := 2*√(Fintype.card N)) (by positivity)
  have θ0 : 0 < ratio A m := ratio_pos
  have θ3 := ratio_third hm h2
  set θ := ratio A m with hθ
  refine ⟨C/θ,by positivity,?_⟩
  set c := C/θ with hc
  have c0 : 0 ≤ c := by positivity
  have Cc : C = c * θ := by rw [hc,div_mul_cancel₀ _ θ0.ne']
  intro u v w τ g l hl hp hu hv hw ho j
  set a := ‖(g : Matrix N N ℂ) - 1‖ with ha
  set ζ := unrest A m l.1 τ u v w with hζ
  have a0 : 0 ≤ a := norm_nonneg _
  have aL : a ≤ 2*√(Fintype.card N) := by
    have := norm_sub_le_two g 1
    rwa [Submonoid.coe_one] at this
  have ζ0 (i : ℕ) : 0 ≤ ζ i := unrest_nonneg i
  induction j with
  | zero =>
    obtain ⟨K,r,b⟩ := start_bump (u := u) (v := v) (w := w) (τ := τ) hl hu hv hw ho
    refine ⟨K,r,a,a^2/4,a0,by positivity,?_,?_,?_,?_⟩
    · refine b.mono (by rw [pow_zero,one_mul]) (by rw [pow_zero,one_mul,pow_two])
        (by rw [pow_zero,one_mul]; exact (by ring : a^4/4 = a^2*(a^2/4)).le)
    · simp [grow]
    · simp only [grow,range_zero,prod_empty,sum_empty,mul_one,mul_zero,add_zero]
      nlinarith only [a0]
    · simp only [grow,range_zero,prod_empty,sum_empty,mul_one,mul_zero,add_zero,pow_zero,one_mul]
      have V : 1 ≤ (1+a)^4 := one_le_pow₀ (by linarith only [a0])
      have k : a^2/4 ≤ a * (2*√(Fintype.card N)) := by nlinarith only [aL,a0]
      have k1 : 0 ≤ c + c^2 + 2*√(Fintype.card N) := by positivity
      have k2 : a^2/4 ≤ (1+a)^4 * ((c + c^2 + 2*√(Fintype.card N)) * a) := by
        have : a * (2*√(Fintype.card N)) ≤ (c + c^2 + 2*√(Fintype.card N)) * a := by
          nlinarith only [mul_nonneg a0 c0,mul_nonneg a0 (sq_nonneg c)]
        exact (k.trans this).trans (le_mul_of_one_le_left (mul_nonneg k1 a0) V)
      linarith only [k2]
  | succ j ih =>
    obtain ⟨K,r,X,Y,X0,Y0,b,hU,hX,hY⟩ := ih
    have ej : rough A (9*m+4) (home m j l.1) (knits A m j τ) (follow A m u τ j) (follow A m v τ j)
      (follow A m w τ j) = ζ j := rfl
    set U := grow c a ζ j
    have U1 : 1 ≤ U := one_le_grow c0 a0 ζ0 j
    have U0 : 0 ≤ U := zero_le_one.trans U1
    have zj := ζ0 j
    have t0 : 0 ≤ θ^j := by positivity
    have t1 : θ^j ≤ 1 := pow_le_one₀ θ0.le (by linarith only [θ3])
    set t := θ^j
    have x0 : 0 ≤ c * ∑ i ∈ range j, ζ i := mul_nonneg c0 (sum_nonneg fun i _ => ζ0 i)
    have ax : a ≤ a + c * ∑ i ∈ range j, ζ i := le_add_of_nonneg_right x0
    set x := a + c * ∑ i ∈ range j, ζ i with hx
    have x0 : 0 ≤ x := a0.trans ax
    obtain ⟨K',r',b'⟩ := adv (home_block hp j) ((mul_le_of_le_one_left a0 t1).trans aL) b
    have ek : knit A m (knits A m j τ) = knits A m (j+1) τ := rfl
    have ef (y : Cell → Uni N) : step A m (follow A m y τ j) (knits A m j τ) = follow A m y τ (j+1) := rfl
    rw [ej,Cc,ek,ef,ef,ef] at b'
    have x' : a + c * ∑ i ∈ range (j+1), ζ i = x + c * ζ j := by
      rw [sum_range_succ,hx]
      ring
    have cz : 0 ≤ c * ζ j := mul_nonneg c0 zj
    have h1 : θ*(t*a) ≤ θ^(j+1)*a := by
      rw [pow_succ]
      exact (by ring : θ*(t*a) = t*θ*a).le
    have h2 : θ*(t*a*X) + c*θ*(ζ j*(t*a + t*a*X)) ≤ θ^(j+1)*a*(X + c*(ζ j*(1+X))) := by
      rw [pow_succ]
      exact (by ring : θ*(t*a*X) + c*θ*(ζ j*(t*a + t*a*X)) = t*θ*a*(X + c*(ζ j*(1+X)))).le
    have h3 : θ*(t*a^2*Y) + c*θ*(ζ j*(t*a^2*Y) + ζ j*(t*a + t*a*X)^2 + (t*a + t*a*X)*(t*a*X) +
        (t*a + t*a*X)^3) ≤ θ^(j+1)*a^2*(Y + c*(ζ j*Y + ζ j*t*U^2 + t*U*(U*x) + t*a*U^3)) := by
      rw [pow_succ]
      exact second_step θ0.le t0 t1 a0 X0 c0 zj hU hX
    obtain ⟨p1,p2⟩ := step_nonneg t0 a0 X0 Y0 c0 zj x0 U0
    refine ⟨K',r',X + c*(ζ j*(1+X)),Y + c*(ζ j*Y + ζ j*t*U^2 + t*U*(U*x) + t*a*U^3),p1,p2,
      b'.mono h1 h2 h3,?_,?_,?_⟩
    · rw [grow_succ]
      have := mul_le_mul_of_nonneg_right hU (by linarith only [cz] : 0 ≤ 1 + c*ζ j)
      linarith only [this]
    · rw [grow_succ,x']
      have p := mul_le_mul_of_nonneg_left hU cz
      have q : 0 ≤ U*(c*ζ j)*(x + c*ζ j) := mul_nonneg (mul_nonneg U0 cz) (add_nonneg x0 cz)
      linarith only [p,q,hX]
    · rw [grow_succ,x',sum_range_succ,pow_succ]
      have k := tail_number (θ := θ) θ3 t0 a0 ax U1 zj Y0 c0 (c₁ := 4*c + c^2 + 2*√(Fintype.card N))
        (by linarith only [c0,Real.sqrt_nonneg (Fintype.card N : ℝ)]) hY
      rwa [mul_comm θ t] at k

theorem gauge_second (h : (Axis → ℤ) → Uni N) (u v w : Cell → Uni N) (e : Cell) :
    ‖((regauge h v e : Uni N) : Matrix N N ℂ) + (regauge h w e : Uni N) -
      (2:ℝ) • ((regauge h u e : Uni N) : Matrix N N ℂ)‖ =
        ‖(v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ)‖ := by
  have k : ((regauge h v e : Uni N) : Matrix N N ℂ) + (regauge h w e : Uni N) -
      (2:ℝ) • ((regauge h u e : Uni N) : Matrix N N ℂ) = (h e.1 : Matrix N N ℂ) *
        ((v e : Matrix N N ℂ) + (w e : Matrix N N ℂ) - (2:ℝ) • (u e : Matrix N N ℂ)) *
          (((h (e.1 + unit e.2))⁻¹ : Uni N) : Matrix N N ℂ) := by
    simp only [regauge_apply,Submonoid.coe_mul,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,
      Matrix.smul_mul]
  rw [k,norm_mul_uni,norm_uni_mul]

/-- **The effect of a changed link.** -/
theorem change (A : Finset Axis) (N : Type) [Fintype N] [DecidableEq N] (hm : 1 ≤ m)
    (h2 : 2 ≤ A.card) : ∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧ ∀ {u v w τ : Cell → Uni N} {g : Uni N} {l : Cell},
      l.2 ∈ A → (∀ c ∉ A, l.1 c = 0) → u l = τ l → v l = τ l * g → w l = τ l * g⁻¹ →
      (∀ e, e ≠ l → v e = u e ∧ w e = u e) → ∀ (J : ℕ) {e : Cell}, e.2 ∈ A →
        ‖(follow A m v τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)‖ ≤
          ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ *
            grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J ∧
        ‖(follow A m w τ J e : Matrix N N ℂ) - (follow A m u τ J e : Matrix N N ℂ)‖ ≤
          ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ *
            grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J ∧
        ‖(follow A m v τ J e : Matrix N N ℂ) + (follow A m w τ J e : Matrix N N ℂ) -
            (2:ℝ) • (follow A m u τ J e : Matrix N N ℂ)‖ ≤
          (ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖)^2 + ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖^2 *
            (grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J^4 *
              (C * (‖(g : Matrix N N ℂ) - 1‖ +
                ∑ i ∈ range J, ratio A m^i * unrest A m l.1 τ u v w i))) ∧
        (e ∉ near A (home m J l.1) → follow A m v τ J e = follow A m u τ J e ∧
          follow A m w τ J e = follow A m u τ J e) := by
  obtain ⟨c,c0,h⟩ := chain (m := m) A N hm h2
  refine ⟨c,4*c + c^2 + 2*√(Fintype.card N),c0,by positivity,?_⟩
  intro u v w τ g l hl hp hu hv hw ho J e he
  obtain ⟨K,r,X,Y,X0,Y0,b,hU,hX,hY⟩ := h hl hp hu hv hw ho J
  have θ0 : 0 ≤ ratio A m := ratio_nonneg
  have a0 : 0 ≤ ‖(g : Matrix N N ℂ) - 1‖ := norm_nonneg _
  have ζ0 (i : ℕ) : 0 ≤ unrest A m l.1 τ u v w i := unrest_nonneg i
  have U0 := one_le_grow c0 a0 ζ0 J
  have x0 : 0 ≤ ∑ i ∈ range J, unrest A m l.1 τ u v w i := sum_nonneg fun i _ => ζ0 i
  have n0 : 0 ≤ ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ := mul_nonneg (pow_nonneg θ0 J) a0
  have k1 := b.up_le he
  have k2 := b.down_le he
  have k3 := b.bend_le he
  rw [gauge_dist] at k1 k2
  rw [gauge_second] at k3
  have s : ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ + ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ * X ≤
      ratio A m^J * ‖(g : Matrix N N ℂ) - 1‖ *
        grow c ‖(g : Matrix N N ℂ) - 1‖ (unrest A m l.1 τ u v w) J := by
    have := mul_le_mul_of_nonneg_left hU n0
    linarith only [this]
  refine ⟨k1.trans s,k2.trans s,k3.trans (add_le_add_right ?_ _),fun hn => ?_⟩
  swap
  · obtain ⟨o1,o2,-⟩ := b.out e he hn
    simp only [regauge_apply] at o1 o2
    exact ⟨mul_left_cancel (mul_right_cancel o1),mul_left_cancel (mul_right_cancel o2)⟩
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hY) (mul_nonneg (pow_nonneg θ0 J) (sq_nonneg _))
  refine le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c0)
    (pow_nonneg (zero_le_one.trans U0) 4)) (mul_nonneg (pow_nonneg θ0 J)
      (add_nonneg a0 (mul_nonneg c0 x0))))

end

end
end Theory.WilsonBump
