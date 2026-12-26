import math.EventFullReadout

/-!
# How many canonical pairs must a Gaussian explanation have?

The input shifts may be repositioned freely in the competing model.
The output shifts may be repositioned too, with arbitrary multiplicative
gains on rows and columns. One reference column removes the row gains.
The resulting matrix has rank at most the real dimension plus one.
For a Jacobi transfer its rank is twice the number of measured axes.
-/

namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Real
open scoped Matrix.Norms.Operator

variable {m d : ℕ}
abbrev Label (m : ℕ) := Fin m ⊕ Fin m

def row (p : Record m) : Label m → Report m := Sum.elim (fun _ => p.1) (fun _ => p.2)
def index : Label m → Fin m := Sum.elim id id

/-- The first group of non-reference columns is momentum, the second position. -/
def entry (p : Record m) (i : Label m) : Option (Label m) → ℝ
  | none => (row p i).base (index i)
  | some (.inl j) => (row p i).momentum (index i) j
  | some (.inr j) => (row p i).position (index i) j

def sign : Label m → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

def response (p : Record m) := fromBlocks p.1.A p.1.B p.2.A p.2.B

theorem response_eq (p : Record m) (i j : Label m) :
    response p i j = sign j *
      ((1 + Relational.cost (entry p i none) - Relational.cost (entry p i (some j))) / 2) := by
  cases i <;> cases j <;>
    simp [response,entry,row,index,sign,Report.A,Report.B] <;> ring

theorem full_rank [NeZero m] (F : Tidal m) (t : ℝ) :
    (response (sample F t)).rank = 2*m := by
  let N := fromBlocks (D F t)ᵀ (-(B F t)ᵀ) (-(C F t)ᵀ) (A F t)ᵀ
  have w (x y : Data m) := wronskian F.symm (deviation F.cont 0 x)
    (deviation F.cont 0 y) 0 t
  have ac : (A F t)ᵀ * C F t = (C F t)ᵀ * A F t := by
    apply sub_eq_zero.mp
    simpa [A,C,JacobiEvolution.J,V,initial F.cont] using w (1,0) (1,0)
  have bd : (B F t)ᵀ * D F t = (D F t)ᵀ * B F t := by
    apply sub_eq_zero.mp
    simpa [B,D,JacobiEvolution.J,V,initial F.cont] using w (0,1) (0,1)
  have ad : (A F t)ᵀ * D F t - (C F t)ᵀ * B F t = 1 := by
    simpa [A,B,C,D,JacobiEvolution.J,V,initial F.cont] using w (1,0) (0,1)
  have da : (D F t)ᵀ * A F t - (B F t)ᵀ * C F t = 1 := by
    simpa [A,B,C,D,JacobiEvolution.J,V,initial F.cont] using congrArg Neg.neg (w (0,1) (1,0))
  have inv : N * response (sample F t) = 1 := by
    simp only [N,response,sample_eq,A_encode,B_encode]
    rw [← fromBlocks_one,fromBlocks_multiply,fromBlocks_inj]
    simp only [neg_mul]
    exact ⟨by simpa [sub_eq_add_neg] using da,by rw [bd,add_neg_cancel],
      by rw [ac,neg_add_cancel],by simpa [sub_eq_add_neg,add_comm] using ad⟩
  have a := rank_mul_le_right N (response (sample F t))
  rw [inv,rank_one] at a
  simpa [Label,two_mul] using (rank_le_card_width _).antisymm a

/-- A fit by an arbitrary Euclidean Gaussian kernel with positive independent gains. -/
def Fits (p : Record m) (d : ℕ) : Prop :=
  ∃ (x : Label m → Fin d → ℝ) (y : Option (Label m) → Fin d → ℝ)
    (r : Label m → ℝ) (s : Option (Label m) → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
    ∀ i j, entry p i j = r i * s j * exp (-π * ∑ k, (x i k - y j k)^2)

theorem Fits.bound {p : Record m} (f : Fits p d) : (response p).rank ≤ d+1 := by
  obtain ⟨x,y,r,s,hr,hs,e⟩ := f
  have h (i : Label m) (j : Option (Label m)) :
      Relational.cost (entry p i j) =
      (Relational.cost (r i) + ∑ k, (x i k)^2) +
      (Relational.cost (s j) + ∑ k, (y j k)^2) - 2 * ∑ k, x i k * y j k := by
    rw [e,Relational.cost,log_mul (mul_pos (hr i) (hs j)).ne' (exp_pos _).ne',
      log_mul (hr i).ne' (hs j).ne',log_exp,Relational.cost,Relational.cost]
    simp_rw [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    field_simp
    ring
  let c (j : Option (Label m)) := Relational.cost (s j) + ∑ k, (y j k)^2
  let X : Matrix (Label m) (Option (Fin d)) ℝ := Matrix.of fun i k =>
    k.elim 1 (x i)
  let Y : Matrix (Option (Fin d)) (Label m) ℝ := Matrix.of fun k j =>
    sign j * k.elim ((1 + c none - c (some j)) / 2) (fun l => y (some j) l - y none l)
  have a : response p = X*Y := by
    ext i j
    rw [response_eq,h,h,Matrix.mul_apply,Fintype.sum_option]
    simp only [X,Y,Matrix.of_apply,Option.elim_none,Option.elim_some,one_mul,c]
    simp_rw [mul_left_comm (x i _) (sign j),← Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [a]
  exact (rank_mul_le_left _ _).trans (by simpa using X.rank_le_card_width)

theorem pairs [NeZero m] (F : Tidal m) (t : ℝ) (f : Fits (sample F t) (2*d)) :
    m ≤ d := by
  have a := f.bound
  rw [full_rank] at a
  omega

end
end Theory.JacobiEvolution.Coupled.Full
