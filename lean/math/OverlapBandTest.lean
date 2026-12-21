import math.OverlapCounting

/-!
# Checking arbitrarily many spectral intervals at once

The inequalities depend only on the supplied power sums and
a proposed dimension bound. Each tested interval uses three
orders, which may overlap those of other intervals.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
variable {a b c θ p q t H X : ℝ}

def Certified (F : ℝ → ℝ) (d : ℕ) (t H : ℝ) :=
  ∃ a b c X θ : ℝ, a < b ∧ b < c ∧ b < 1 ∧ c ≤ 1 ∧ b ≠ 0 ∧
    0 < X ∧ 0 < H ∧ 0 ≤ t ∧ θ = (1-b)/(1-a) ∧
    θ*X^(a-b)*F a+(1-θ)*X^(1-b)*(d*t)+(1/H)^(c-b)*F c < F b

variable {κ : Type*} [Fintype κ] {d : ℕ} {A B : κ → ℝ}

theorem Certified.locate (h : Certified F d t H) (D : Spectrum ι F) (l : Fintype.card ι ≤ d) :
    ∃ j, t < D.Q j ∧ D.Q j < H := by
  obtain ⟨a,b,c,X,θ,m,n,z,j,s,x,y,g,e,k⟩ := h
  have u : 0 ≤ 1-θ :=
    sub_nonneg.mpr (by rw [e]; exact (div_le_one (sub_pos.mpr (m.trans z))).mpr (by linarith))
  refine force D m n z j s x y g e (lt_of_le_of_lt ?_ k)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l) g) (by positivity))) le_rfl

theorem exclude (D : Spectrum ι F) (hd : Fintype.card ι ≤ d) (hn : d < Fintype.card κ + 2)
    (u : 0 ≤ a) (v : 0 ≤ t) (r : t ≤ H)
    (j : F a < t^a) (k : (d:ℝ)*H < 1)
    (p : ∀ i, Certified F d (A i) (B i))
    (sep : ∀ i l, i ≠ l → B i ≤ A l ∨ B l ≤ A i)
    (lo : ∀ i, t ≤ A i) (hi : ∀ i, B i ≤ H) : False := by
  have w : (Fintype.card ι:ℝ)*H < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (v.trans r)) k
  exact (hd.trans_lt hn).not_ge
    (count D.Q (fun i => (p i).locate D hd) sep r lo hi (bottom D u v j) (top D w))

open Matrix RenyiRange
open scoped ComplexOrder MatrixOrder

theorem dimension [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} (p : ρ.PosSemidef) (q : σ.PosSemidef)
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (hn : d < Fintype.card κ + 2)
    (u : 0 ≤ a) (v : 0 ≤ t) (r : t ≤ H)
    (j : petz ρ σ (1-a) < t^a) (k : (d:ℝ)*H < 1)
    (m : ∀ i, Certified (fun s => petz ρ σ (1-s)) d (A i) (B i))
    (sep : ∀ i l, i ≠ l → B i ≤ A l ∨ B l ≤ A i)
    (lo : ∀ i, t ≤ A i) (hi : ∀ i, B i ≤ H) :
    d < Fintype.card ι := by
  obtain ⟨D⟩ := spectrum p q hρ hσ
  exact lt_of_not_ge fun hd => exclude D hd hn u v r j k m sep lo hi

end
end Theory.OverlapDimension.Bands
