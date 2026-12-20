import math.HeightCoefficient

/-!
# Charge dependence distinguishes any single emission from a two-part split
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
def gradient (N j : ℕ) : ℝ :=
  ((1+(N:ℝ)⁻¹)^(j+1) - ((N:ℝ)⁻¹)^(j+1)) / dressing N j

def speed (N j : ℕ) : ℝ := (j+2:ℝ)*gradient N j

def contrast (N a b : ℕ) : ℝ := speed N a + speed N b - speed N (a+b)

variable {a b k l q : ℕ}

theorem positive_gradient (N : ℕ) (h : 2 ≤ q) : 0 < gradient N q := by
  apply div_pos _ (positive_dressing h N)
  exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))

theorem ratio_eq (N : ℕ) (h : 2 ≤ q) :
    slope N q / factor N q = (gradient N q:ℂ) := by
  rw [slope,factor,gradient,show (-(N:ℂ)⁻¹ + -1) = -1*(1+(N:ℂ)⁻¹) by ring,
    show -(N:ℂ)⁻¹ = -1*(N:ℂ)⁻¹ by ring,mul_pow,mul_pow,pow_succ (-1:ℂ)]
  push_cast
  have a : (dressing N q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (positive_dressing h N).ne'
  field_simp
  ring

theorem change_diff (N k l : ℕ) (h : 2 ≤ q) :
    changeAt N k q - changeAt N l q = ((k:ℂ)-l) * (speed N q:ℂ) := by
  rw [changeAt,changeAt,moment,moment,speed,Complex.ofReal_mul,← ratio_eq N h]
  push_cast
  ring

theorem descending (N : ℕ) (h : 2 ≤ a) (d : a ≤ b) :
    gradient N b ≤ gradient N a := by
  rw [gradient,gradient,div_le_div_iff₀ (positive_dressing (h.trans d) N) (positive_dressing h N)]
  let x := (N:ℝ)⁻¹
  let y := 1+x
  have p : 0 ≤ x := by unfold x; positivity
  have z : x ≤ y := by unfold y; linarith
  have t : 0 ≤ y := p.trans z
  have s := sub_nonneg.mpr (pow_le_pow_left₀ p z (b-a))
  have r := sub_nonneg.mpr (pow_le_pow_left₀ p z 2)
  have w := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg t
    (pow_nonneg p (a-1))) (pow_nonneg t (a-1))) s) r
  unfold dressing
  rw [show b+1 = a-1+2+(b-a) by omega,show a+1 = a-1+2 by omega,
    show b-1 = a-1+(b-a) by omega]
  simp only [pow_add]
  unfold y x at w
  linarith only [w]

theorem separates (N : ℕ) (u : 2 ≤ a) (v : 2 ≤ b) :
    0 < contrast N a b := by
  have x := descending N u (show a ≤ a+b by omega)
  have y := descending N v (show b ≤ a+b by omega)
  have z := positive_gradient N (show 2 ≤ a+b by omega)
  rw [contrast,speed,speed,speed,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ (a:ℝ)+2),
    mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (b:ℝ)+2),z]

def gap (N k l a b : ℕ) : ℝ := ((l:ℝ)-k)*contrast N a b

theorem signed_gap (N : ℕ) (u : 2 ≤ a) (v : 2 ≤ b) (d : a ≤ k) (e : k < l) :
    (changeAt N k (a+b) + (changeAt N l a + changeAt N (l-a) b)) -
      ((changeAt N k a + changeAt N (k-a) b) + changeAt N l (a+b)) =
        (gap N k l a b:ℂ) := by
  rw [show ∀ s t u v w x : ℂ, (s+(t+u))-((v+w)+x) = (s-x)+(t-v)+(u-w) from
    fun _ _ _ _ _ _ => by ring,change_diff N k l (by omega : 2 ≤ a+b),
    change_diff N l k u,change_diff N (l-a) (k-a) v,
    Nat.cast_sub (d.trans e.le),Nat.cast_sub d,gap,contrast]
  push_cast
  ring

theorem gap_pos (N : ℕ) (u : 2 ≤ a) (v : 2 ≤ b) (e : k < l) :
    0 < gap N k l a b :=
  mul_pos (sub_pos.mpr (by exact_mod_cast e)) (separates N u v)

theorem eight : gap 8 6 8 2 2 = 10981/1638 := by
  norm_num [gap,contrast,speed,gradient,dressing]

end
end Theory.Giant.Sea.Height
