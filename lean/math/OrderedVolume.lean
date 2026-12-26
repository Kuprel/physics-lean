import Mathlib
import math.Irreducible

/-!
# Ordered volumes and recovery from three linear observations

A lower bound on the determinant of three rows, together with an
entrywise upper bound, yields an explicit stability constant by Cramer's
rule. For the functions A x + B, x² and x⁴ the determinant has a
factorization with a positive Vandermonde factor on increasing samples.
-/
namespace Theory.OrderedVolume
noncomputable section
set_option autoImplicit false
open Set

abbrev Row := Fin 3 → ℝ

def dot (u v : Row) : ℝ := u 0*v 0 + u 1*v 1 + u 2*v 2
def cross (u v : Row) : Row :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]
def det (u v w : Row) := dot u (cross v w)

theorem cycle (u v w : Row) : det u v w = det v w u := by
  simp [det,dot,cross]
  ring

theorem differences (u v w : Row) : det u v w = det u (v-u) (w-v) := by
  simp [det,dot,cross]
  ring

theorem cramer (u v w z : Row) (i : Fin 3) :
    det u v w * z i = dot u z * cross v w i + dot v z * cross w u i + dot w z * cross u v i := by
  fin_cases i <;> simp [det,dot,cross] <;> ring

variable {B E L : ℝ} {u v w z : Row}

def Bounded (B : ℝ) (u : Row) := ∀ i, |u i| ≤ B

theorem cross_le (a : Bounded B u) (b : Bounded B v) (i : Fin 3) :
    |cross u v i| ≤ 2*B^2 := by
  have c := (abs_nonneg _).trans (a 0)
  have k (j l : Fin 3) : |u j*v l| ≤ B^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (a j) (b l) (abs_nonneg _) c
  have d (j l : Fin 3) : |u j*v l-u l*v j| ≤ 2*B^2 :=
    (abs_sub _ _).trans (by linarith [k j l,k l j])
  fin_cases i
  · exact d 1 2
  · exact d 2 0
  exact d 0 1

theorem recover (a : Bounded B u) (b : Bounded B v) (c : Bounded B w)
    (h : 0 < L) (d : L ≤ det u v w)
    (x : |dot u z| ≤ E) (y : |dot v z| ≤ E) (r : |dot w z| ≤ E) (i : Fin 3) :
    |z i| ≤ (6*B^2/L)*E := by
  have e := (abs_nonneg _).trans x
  have f (s t j : Row) (l : |dot s z| ≤ E) (m : Bounded B t) (n : Bounded B j) :
      |dot s z * cross t j i| ≤ E*(2*B^2) := by
    rw [abs_mul]
    exact mul_le_mul l (cross_le m n _) (abs_nonneg _) e
  have g : |det u v w * z i| ≤ 6*B^2*E := by
    rw [cramer]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (f _ _ _ x b c) (f _ _ _ y c a))) (f _ _ _ r a b)).trans_eq ?_)
    ring
  rw [abs_mul,abs_of_pos (h.trans_le d)] at g
  rw [div_mul_eq_mul_div,le_div_iff₀ h,mul_comm]
  exact (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans g

/-- A bound for every triple separated from zero and from one another by d. -/
def Lower (F : ℝ → Row) (T d m : ℝ) : Prop :=
  ∀ x y z : ℝ, d ≤ x → x+d ≤ y → y+d ≤ z → z ≤ T → m ≤ det (F x) (F y) (F z)

def basis (x : ℝ) : Row := ![18/25*x+7/25,x^2,x^4]

theorem vandermonde (x y z : ℝ) :
    det (basis x) (basis y) (basis z) =
    (y-x)*(z-x)*(z-y)*(18/25*x*y*z*(x+y+z) + 7/25*(x+y)*(x+z)*(y+z)) := by
  simp [basis,det,cross,dot]
  ring

theorem basis_lower {a : ℝ → ℝ} {T : ℝ} (start : ∀ t ∈ Icc 0 T, 1 ≤ a t)
    (growth : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → (t-s)/2 ≤ a t-a s)
    {d : ℝ} (hd : 0 ≤ d) :
    Lower (fun t => basis (a t)) T d (d^3/32) := by
  intro x y z hx hxy hyz hz
  have s : 0 ≤ x := hd.trans hx
  have p := start x ⟨s,by linarith⟩
  have q := start y ⟨by linarith,by linarith⟩
  have r := start z ⟨by linarith,hz⟩
  have l : d/2 ≤ a y-a x := by linarith [growth x y s (by linarith) (by linarith)]
  have m : d/2 ≤ a z-a y := by linarith [growth y z (by linarith) (by linarith) hz]
  have n : d/2 ≤ a z-a x := by linarith
  have X : 0 ≤ a x := by linarith
  have Y : 0 ≤ a y := by linarith
  have Z : 0 ≤ a z := by linarith
  have w : 1/4 ≤ 18/25*a x*a y*a z*(a x+a y+a z) + 7/25*(a x+a y)*(a x+a z)*(a y+a z) := by
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ 7/25*(1:ℝ)*1*1 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  rw [vandermonde]
  have d₀ : 0 ≤ d/2 := by positivity
  have u₀ := d₀.trans l
  have v₀ := d₀.trans m
  have w₀ := d₀.trans n
  calc
    _ = d/2*(d/2)*(d/2)*(1/4) := by ring
    _ ≤ _ := by gcongr

end
end Theory.OrderedVolume
