import math.WilsonLump
import math.WilsonLevelFine
/-!
# The sizes of the errors `rests` and `seconds`

The numbers `rests` and `seconds` are defined by a recursion in which each level of the lines costs one or two levels
of the norm. Here a_q and ζ_{j,q} are random. The norm of a_{n+i} in L^p with p = 2^(n+i+1) is at most 2^i α, and the
norm of ζ_{j,n+i} is at most w 4^i y_j, where the numbers y_j grow at least by the factor 16 and y_J is small
(`Scale`). Then `rests` has at the level j the size θ^j α 8^i K y_j (`rests_size`), and `seconds` has at the last
level the size θ^J 2 (256 α⁴ + 2 L α² y_0) with L = c (1024 w + 32 K) (`seconds_size`).
-/

set_option autoImplicit false

namespace Theory.WilsonNoiseLevel
open Finset MeasureTheory Theory.WilsonSize Theory.WilsonLevel Theory.WilsonLump
noncomputable section

/-- The conditions for the numbers in the recursion. -/
structure Scale (J : ℕ) (θ c w α K M : ℝ) (y : ℕ → ℝ) : Prop where
  θ0 : 0 ≤ θ
  c0 : 0 ≤ c
  w0 : 0 ≤ w
  α0 : 0 ≤ α
  y0 : ∀ j, 0 ≤ y j
  grow : ∀ j < J, 16 * y j ≤ y (j+1)
  decay : ∀ j, θ * y (j+1) ≤ y j / 2
  small : M * y J ≤ 1
  start : 4 * α ≤ K * y 0
  large : 16 * (c * w) ≤ K
  top : 8 * K ≤ M

namespace Scale
variable {J : ℕ} {θ c w α K M : ℝ} {y : ℕ → ℝ} (s : Scale J θ c w α K M y)
include s

theorem K0 : 0 ≤ K := (mul_nonneg (by norm_num) (mul_nonneg s.c0 s.w0)).trans s.large

theorem M0 : 0 ≤ M := (mul_nonneg (by norm_num) s.K0).trans s.top

/-- The lower levels are much smaller. -/
theorem tiny (t : ℕ) : ∀ j, j + t = J → M * (16^t * y j) ≤ 1 := by
  induction t with
  | zero =>
    rintro j rfl
    rw [pow_zero,one_mul]
    exact s.small
  | succ t ih =>
    intro j h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ s.M0) (ih (j+1) (by omega))
    calc (16:ℝ)^(t+1) * y j = 16^t * (16 * y j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (s.grow j (by omega)) (by positivity)

theorem tiny_K {t j : ℕ} (h : j + t = J) : 8 * (16^t * (K * y j)) ≤ 1 := by
  have a := mul_le_mul_of_nonneg_right s.top (mul_nonneg (by positivity : (0:ℝ) ≤ 16^t) (s.y0 j))
  linarith only [a,s.tiny t j h]

/-- The numbers θ^j y_j decrease. -/
theorem fall (j : ℕ) : θ^j * y j ≤ (1/2)^j * y 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := mul_le_mul_of_nonneg_left (s.decay j) (pow_nonneg s.θ0 j)
    rw [pow_succ,pow_succ]
    linarith only [a,ih]

/-- One step of the recursion for `rests`. -/
theorem rest_number {j t i : ℕ} (h : j + (t+1) = J) (hi : i ≤ t+1) :
    θ * (θ^j * (α * (8^i * (K * y j)))) + c * θ * (w * (4^(i+1) * y j) *
      (θ^j * (2^(i+1) * α) + θ^j * (α * (8^(i+1) * (K * y j))))) ≤ θ^(j+1) * (α * (8^i * (K * y (j+1)))) := by
  have hy := s.y0 j
  have k0 := s.K0
  have c0 := s.c0
  have w0 := s.w0
  have cw := mul_nonneg s.c0 s.w0
  have D0 : (0:ℝ) < 2^i := by positivity
  have e4 : (4:ℝ)^i = (2^i)^2 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
  have e8 : (8:ℝ)^i = (2^i)^3 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
  have u : 4 * ((2^i)^2 * (K * y j)) ≤ 1 := by
    have a : (4:ℝ)^i ≤ 16^(t+1) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) i).trans (pow_le_pow_right₀ (by norm_num) hi)
    have b := mul_le_mul_of_nonneg_right a (mul_nonneg k0 hy)
    have p : 0 ≤ (4:ℝ)^i * (K * y j) := by positivity
    rw [← e4]
    linarith only [b,p,s.tiny_K h]
  have v : K * y j + c * w * (4 * y j * (2 + 2 * (4 * ((2^i)^2 * (K * y j))))) ≤ K * y (j+1) := by
    have a := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ c * w * (8 * y j))
    have b := mul_le_mul_of_nonneg_right s.large hy
    have d := mul_le_mul_of_nonneg_left (s.grow j (by omega)) k0
    have p : 0 ≤ K * y j := by positivity
    linarith only [a,b,d,p]
  have r := mul_le_mul_of_nonneg_left v
    (mul_nonneg (mul_nonneg s.θ0 (pow_nonneg s.θ0 j)) (mul_nonneg s.α0 (pow_nonneg D0.le 3)))
  rw [pow_succ 4,pow_succ 2,pow_succ 8,pow_succ θ,e4,e8]
  linarith only [r]

/-- The part of the bound for `seconds` which grows from level to level. -/
def _root_.Theory.WilsonNoiseLevel.gain (c w α K y : ℝ) (j : ℕ) : ℝ :=
  256 * α^4 + c * (1024 * w + 32 * K) * (α^2 * (y * (2 - 2 * (1/2)^j)))

theorem gain_nonneg (j : ℕ) : 0 ≤ gain c w α K (y 0) j := by
  have c0 := s.c0
  have w0 := s.w0
  have k0 := s.K0
  have hy := s.y0 0
  have h : 0 ≤ (2:ℝ) - 2 * (1/2)^j := by linarith only [(pow_le_one₀ (by norm_num) (by norm_num) : (1/2:ℝ)^j ≤ 1)]
  unfold gain
  positivity

/-- One step of the recursion for `seconds`. -/
theorem second_number {j t i : ℕ} (h : j + (t+1) = J) (hi : i ≤ t) :
    θ * (θ^j * (16^i * (gain c w α K (y 0) j * (1 + (1/2)^(t+1))))) + c * θ * (
      w * (4^(i+1) * y j) * (θ^j * (16^(i+1) * (gain c w α K (y 0) j * (1 + (1/2)^(t+1))))) +
      w * (4^(i+2) * y j) * (θ^j * (2^(i+2) * α) + θ^j * (α * (8^(i+2) * (K * y j))))^2 +
      (θ^j * (2^(i+1) * α) + θ^j * (α * (8^(i+1) * (K * y j)))) * (θ^j * (α * (8^(i+1) * (K * y j))))) ≤
    θ^(j+1) * (16^i * (gain c w α K (y 0) (j+1) * (1 + (1/2)^t))) := by
  have hy := s.y0 j
  have k0 := s.K0
  have c0 := s.c0
  have w0 := s.w0
  have α0 := s.α0
  have θ0 := s.θ0
  have cw := mul_nonneg s.c0 s.w0
  have G0 := s.gain_nonneg j
  have D1 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have e4 : (4:ℝ)^i = (2^i)^2 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
  have e8 : (8:ℝ)^i = (2^i)^3 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
  have e16 : (16:ℝ)^i = (2^i)^4 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
  -- the relative error is small
  have u : 64 * ((2^i)^3 * (K * y j)) ≤ 1 := by
    have a : (8:ℝ)^i ≤ 16^t :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) i).trans (pow_le_pow_right₀ (by norm_num) hi)
    have b := mul_le_mul_of_nonneg_right a (mul_nonneg k0 hy)
    have p : 0 ≤ (16:ℝ)^t * (K * y j) := by positivity
    have q := s.tiny_K h
    rw [pow_succ] at q
    rw [← e8]
    linarith only [b,p,q]
  -- the factors have a product of at most 2
  have v : 64 * (c * w) * ((2^i)^2 * y j) ≤ (1/2)^(t+1) / 2 := by
    have a : (4:ℝ)^i ≤ 4^t := pow_le_pow_right₀ (by norm_num) hi
    have b := mul_le_mul_of_nonneg_right a hy
    have q := s.tiny_K h
    have d := mul_le_mul_of_nonneg_right s.large (by positivity : 0 ≤ 8 * (16^(t+1) * y j))
    have f : (64 * (c * w) * (4^t * y j)) * 4^t ≤ 1/32 := by
      have g : (16:ℝ)^t = 4^t * 4^t := by rw [← mul_pow]; norm_num
      rw [pow_succ,g] at d q
      linarith only [d,q]
    have z : 64 * (c * w) * (4^t * y j) ≤ 1/32 * (1/4)^t := by
      have P : (0:ℝ) < 4^t := by positivity
      rw [one_div_pow,mul_one_div,le_div_iff₀ P]
      exact f
    have o : (1/4:ℝ)^t ≤ (1/2)^t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    have r := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 64 * (c * w))
    have p : (0:ℝ) ≤ (1/2)^t := by positivity
    rw [← e4,pow_succ]
    linarith only [r,z,o,p]
  set T : ℝ := θ^j with hT
  set D : ℝ := 2^i
  set G : ℝ := gain c w α K (y 0) j with hG
  set p : ℝ := (1/2)^(t+1) with hp
  have T0 : 0 ≤ T := pow_nonneg θ0 j
  have D0 : 0 ≤ D := zero_le_one.trans D1
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ep : (1/2:ℝ)^t = 2 * p := by rw [hp,pow_succ]; ring
  have eG : gain c w α K (y 0) (j+1) = G + c * (1024*w + 32*K) * (α^2 * ((1/2)^j * y 0)) := by
    simp only [hG,gain,pow_succ]
    ring
  have hf : T * y j ≤ (1/2)^j * y 0 := s.fall j
  -- the three parts
  have x1 : D^4 * (G * (1+p)) + 64 * (c*w) * (D^2 * y j) * (D^4 * (G * (1+p))) ≤ D^4 * (G * (1 + 2*p)) := by
    have a := mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ D^4 * (G * (1+p)))
    have b := mul_le_mul_of_nonneg_left (by nlinarith only [p0,p1] : (1+p)*(1+p/2) ≤ 1+2*p)
      (by positivity : 0 ≤ D^4 * G)
    linarith only [a,b]
  have x2 : 16 * w * (D^2 * y j) * (T * (4*D*α) + T * (α * (64*D^3*(K * y j))))^2 ≤
      1024 * w * (D^4 * (T^2 * (α^2 * y j))) := by
    have a : T * (4*D*α) + T * (α * (64*D^3*(K * y j))) ≤ T * (8*D*α) := by
      have b := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ T * α)
      have d := mul_le_mul_of_nonneg_left D1 (by positivity : 0 ≤ T * α)
      have f : 0 ≤ T * α * D := by positivity
      linarith only [b,d,f]
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
      (by positivity : 0 ≤ 16 * w * (D^2 * y j))
    linarith only [b]
  have x3 : (T * (2*D*α) + T * (α * (8*D^3*(K * y j)))) * (T * (α * (8*D^3*(K * y j)))) ≤
      32 * K * (D^4 * (T^2 * (α^2 * y j))) := by
    have a : T * (2*D*α) + T * (α * (8*D^3*(K * y j))) ≤ T * (4*D*α) := by
      have b := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ T * α)
      have d := mul_le_mul_of_nonneg_left D1 (by positivity : 0 ≤ T * α)
      have f : 0 ≤ T * α * D := by positivity
      have g : 0 ≤ T * α * (D^3 * (K * y j)) := by positivity
      linarith only [b,d,f,g]
    have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ T * (α * (8*D^3*(K * y j))))
    linarith only [b]
  have x4 : c * (1024*w + 32*K) * (D^4 * (T^2 * (α^2 * y j))) ≤
      T * (D^4 * (c * (1024*w + 32*K) * (α^2 * ((1/2)^j * y 0)) * (1 + 2*p))) := by
    have a := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ c * (1024*w + 32*K) * (D^4 * (T * α^2)))
    have b : 0 ≤ T * (D^4 * (c * (1024*w + 32*K) * (α^2 * ((1/2)^j * y 0)) * (2*p))) := by
      have := s.y0 0
      positivity
    linarith only [a,b]
  have z1 := mul_le_mul_of_nonneg_left x1 T0
  have z2 := mul_le_mul_of_nonneg_left x2 c0
  have z3 := mul_le_mul_of_nonneg_left x3 c0
  have z : T * (D^4 * (G * (1+p))) + T * (64 * (c*w) * (D^2 * y j) * (D^4 * (G * (1+p)))) +
      c * (16 * w * (D^2 * y j) * (T * (4*D*α) + T * (α * (64*D^3*(K * y j))))^2) +
      c * ((T * (2*D*α) + T * (α * (8*D^3*(K * y j)))) * (T * (α * (8*D^3*(K * y j))))) ≤
      T * (D^4 * ((G + c * (1024*w + 32*K) * (α^2 * ((1/2)^j * y 0))) * (1 + 2*p))) := by
    linarith only [z1,z2,z3,x4]
  have r := mul_le_mul_of_nonneg_left z θ0
  rw [eG,ep,pow_succ θ,← hT]
  simp only [pow_succ (4:ℝ) (i+1),pow_succ (2:ℝ) (i+1),pow_succ (8:ℝ) (i+1),pow_succ (4:ℝ) i,pow_succ (2:ℝ) i,
    pow_succ (8:ℝ) i,pow_succ (16:ℝ) i,e4,e8,e16]
  refine le_trans (le_of_eq ?_) (r.trans (le_of_eq ?_)) <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {a : ℕ → Ω → ℝ} {ζ : ℕ → ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- **The size of the errors of the first differences.** -/
theorem rests_size (ha : ∀ i, Small μ (2^(n+i+1)) (a (n+i)) (2^i * α))
    (hz : ∀ j < J, ∀ i ≤ J-j+1, Small μ (2^(n+i+1)) (ζ j (n+i)) (w * (4^i * y j))) :
    ∀ j ≤ J, ∀ i ≤ J-j+1, Small μ (2^(n+i+1))
      (fun ω => rests θ (c*θ) (fun q => a q ω) (fun j q => ζ j q ω) j (n+i)) (θ^j * (α * (8^i * (K * y j)))) := by
  intro j
  induction j with
  | zero =>
    intro _ i _
    refine (ha (i+1)).sq_level.mono ?_
    have b : (4:ℝ)^i ≤ 8^i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have e4 : (4:ℝ)^i = (2^i)^2 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
    have α0 := s.α0
    calc (2^(i+1) * α)^2 = 4^i * (α * (4 * α)) := by rw [e4]; ring
      _ ≤ 8^i * (α * (K * y 0)) := mul_le_mul b (mul_le_mul_of_nonneg_left s.start α0) (by positivity) (by positivity)
      _ = _ := by ring
  | succ j ih =>
    intro hj i hi
    obtain ⟨t,ht⟩ : ∃ t, j + (t+1) = J := ⟨J-j-1,by omega⟩
    have r0 := ih (by omega) i (by omega)
    have r1 := ih (by omega) (i+1) (by omega)
    have z1 := hz j (by omega) (i+1) (by omega)
    have x := (r0.const_mul s.θ0).add (exponent_pos _) ((z1.mul_level
      (((ha (i+1)).const_mul (pow_nonneg s.θ0 j)).add (exponent_pos _) r1)).const_mul (mul_nonneg s.c0 s.θ0))
    exact x.mono (s.rest_number ht (by omega))

/-- **The size of the errors of the second differences.** -/
theorem seconds_size (ha : ∀ i, Small μ (2^(n+i+1)) (a (n+i)) (2^i * α))
    (hz : ∀ j < J, ∀ i ≤ J-j+1, Small μ (2^(n+i+1)) (ζ j (n+i)) (w * (4^i * y j))) :
    ∀ j t, j + t = J → ∀ i ≤ t, Small μ (2^(n+i+1))
      (fun ω => seconds θ (c*θ) (fun q => a q ω) (fun j q => ζ j q ω) j (n+i))
        (θ^j * (16^i * (gain c w α K (y 0) j * (1 + (1/2)^t)))) := by
  intro j
  induction j with
  | zero =>
    intro t _ i _
    have b : Small μ (2^(n+i+1)) (fun ω => (a (n+(i+2)) ω^2)^2) (((2^(i+2) * α)^2)^2) :=
      ((ha (i+2)).sq_level (n := n+i+1)).sq_level
    refine (b.of_eq fun ω => ?_).mono ?_
    · rw [← pow_mul]
      rfl
    · have e16 : (16:ℝ)^i = (2^i)^4 := by rw [← pow_mul,mul_comm i,pow_mul]; norm_num
      have p : (0:ℝ) ≤ (2^i)^4 * (256 * α^4 * (1/2)^t) := by positivity
      rw [e16]
      simp only [gain,pow_zero]
      calc ((2^(i+2) * α)^2)^2 = (2^i)^4 * (256 * α^4) := by ring
        _ ≤ (2^i)^4 * (256 * α^4) + (2^i)^4 * (256 * α^4 * (1/2)^t) := le_add_of_nonneg_right p
        _ = _ := by ring
  | succ j ih =>
    intro t ht i hi
    have ht' : j + (t+1) = J := by omega
    have q0 := ih (t+1) ht' i (by omega)
    have q1 := ih (t+1) ht' (i+1) (by omega)
    have r1 := s.rests_size ha hz j (by omega) (i+1) (by omega)
    have r2 := s.rests_size ha hz j (by omega) (i+2) (by omega)
    have z1 := hz j (by omega) (i+1) (by omega)
    have z2 := hz j (by omega) (i+2) (by omega)
    have a1 := ((ha (i+1)).const_mul (pow_nonneg s.θ0 j)).add (exponent_pos _) r1
    have a2 := (((ha (i+2)).const_mul (pow_nonneg s.θ0 j)).add (exponent_pos _) r2).sq_level (n := n+i+1)
    have z2' : Small μ (2^(n+i+2)) (ζ j (n+(i+2))) (w * (4^(i+2) * y j)) := z2.lower_level (n := n+i+2) (by omega)
    have x := (q0.const_mul s.θ0).add (exponent_pos _) ((((z1.mul_level q1).add (exponent_pos _)
      (z2'.mul_level a2)).add (exponent_pos _) (a1.mul_level r1)).const_mul (mul_nonneg s.c0 s.θ0))
    exact x.mono (s.second_number ht' hi)

end Scale
end
end Theory.WilsonNoiseLevel
