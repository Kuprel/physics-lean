import math.SymmetricMomentsRadial

/-!
# Four readings at two orders with independent unknown gains

For m > b > a > 0 the pairs have orders b-a and b. The two gains
cancel separately. No gain is required to agree across the orders.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law Represents atom)
variable {μ : Measure ℝ} {m a b k : ℕ} {A B w t : ℝ}

variable {P Q R S x y : ℝ}

def readings (μ : Measure ℝ) (m a b : ℕ) (P Q R S : ℝ) :=
  ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
    g * (moment μ (m-a)/moment μ (m-b)) = P ∧
    g * (moment μ (m+b)/moment μ (m+a)) = Q ∧
    h * (moment μ m/moment μ (m-b)) = R ∧
    h * (moment μ (m+b)/moment μ m) = S

def accepts (a b x y : ℝ) :=
  allowed a b (√(x/y)) (√(1/y))

theorem remove_gains (l : Law μ) (q : 0 < Q) (s : 0 < S) :
    readings μ m a b P Q R S ↔
      P/Q = (moment μ (m-a)*moment μ (m+a))/(moment μ (m-b)*moment μ (m+b)) ∧
      R/S = moment μ m ^ 2/(moment μ (m-b)*moment μ (m+b)) := by
  have ha := l.pos (m-a)
  have hb := l.pos (m-b)
  have hc := l.pos m
  have hd := l.pos (m+a)
  have he := l.pos (m+b)
  constructor
  · rintro ⟨g,h,u,v,rfl,rfl,rfl,rfl⟩
    constructor <;> field_simp
  rintro ⟨u,v⟩
  refine ⟨Q*moment μ (m+a)/moment μ (m+b),S*moment μ m/moment μ (m+b),
    by positivity,by positivity,?_,by field_simp,?_,by field_simp⟩
  · field_simp at u ⊢
    linarith only [u]
  field_simp at v ⊢
  linarith only [v]

theorem spread_pos (l : Law μ) (m a : ℕ) : 0 < spread μ m a :=
  div_pos (sqrt_pos.mpr (mul_pos (l.pos _) (l.pos _))) (l.pos _)

theorem spread_sq (l : Law μ) (m a : ℕ) :
    spread μ m a ^ 2 = (moment μ (m-a)*moment μ (m+a)) / (moment μ m)^2 := by
  rw [spread,div_pow,sq_sqrt (mul_pos (l.pos _) (l.pos _)).le]

theorem table_iff (l : Law μ) (p : 0 < P) (q : 0 < Q) (r : 0 < R) (s : 0 < S) :
    readings μ m a b P Q R S ↔
      spread μ m a = √(P/Q/(R/S)) ∧ spread μ m b = √(1/(R/S)) := by
  have i {u v : ℝ} (h : 0 < u) (k : 0 < v) : u = √v ↔ u^2 = v := by
    rw [← sqrt_inj (sq_nonneg u) k.le,sqrt_sq h.le]
  rw [remove_gains l q s,i (spread_pos l m a) (div_pos (div_pos p q) (div_pos r s)),
    i (spread_pos l m b) (one_div_pos.mpr (div_pos r s)),spread_sq l,spread_sq l]
  have hc := l.pos m
  have hb := l.pos (m-b)
  have he := l.pos (m+b)
  constructor
  · rintro ⟨u,v⟩
    rw [u,v]
    constructor <;> field_simp
  rintro ⟨u,v⟩
  have h : R/S = moment μ m ^ 2/(moment μ (m-b)*moment μ (m+b)) := by
    field_simp at v ⊢
    linarith only [v]
  refine ⟨?_,h⟩
  rw [h] at u
  field_simp at u ⊢
  linarith only [u]

theorem classification (ha : 0 < a) (hb : a < b) (hm : b < m)
    (p : 0 < P) (q : 0 < Q) (r : 0 < R) (s : 0 < S) :
    (∃ μ : Measure ℝ, Law μ ∧ readings μ m a b P Q R S) ↔ accepts a b (P/Q) (R/S) := by
  rw [accepts,← radial_complete ha hb hm]
  apply exists_congr
  intro μ
  exact and_congr_right fun l => table_iff l p q r s

end
end Theory.SymmetricMoments
