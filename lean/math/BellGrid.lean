import math.GrothendieckThree

/-!
# Reducing all finite spin experiments to one rational grid

Rounding toward zero keeps each vector in the unit ball. Rounding the two
settings changes a normalized Bell score by at most 6/N, independently of
the number of settings. This independence is essential for a bound on K.
-/
namespace Theory.BellGrid
open GrothendieckThree

/-- The mesh includes both endpoints. -/
abbrev Code (N : ℕ) := Fin (2*N+1)
def value (N : ℕ) (i : Code N) : ℚ := ((i.val : ℚ) - N) / N
abbrev size (N : ℕ) := (2*N+1)^3

def raw (N : ℕ) (i : Fin (size N)) (k : Fin 3) : ℚ :=
  value N (finFunctionFinEquiv.symm i k)

def point (N : ℕ) (i : Fin (size N)) : Fin 3 → ℚ :=
  if ∑ k, raw N i k ^ 2 ≤ 1 then raw N i else 0

def gram (N : ℕ) (i j : Fin (size N)) : ℚ := ∑ k, point N i k * point N j k

noncomputable section
variable {N m n : ℕ}

theorem truncate (hN : 0 < N) {x : ℝ} (h : |x| ≤ 1) :
    ∃ i : Code N, |(value N i : ℝ)| ≤ |x| ∧ |x - (value N i : ℝ)| ≤ 1/N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let k := ⌊|x| * N⌋₊
  have hk : k ≤ N := Nat.floor_le_of_le (by nlinarith)
  have hl : (k:ℝ) ≤ |x| * N := Nat.floor_le (by positivity)
  have hu : |x| * N < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  rcases le_total 0 x with hx|hx
  · refine ⟨⟨N+k,by omega⟩,?_⟩
    rw [abs_of_nonneg hx] at hl hu
    simp only [value,Rat.cast_div,Rat.cast_natCast,Nat.cast_add,
      add_sub_cancel_left, abs_of_nonneg hx,abs_of_nonneg (by positivity : (0:ℝ) ≤ k/N)]
    rw [abs_le,div_le_iff₀ hn]
    refine ⟨hl,?_⟩
    constructor <;> field_simp <;> linarith
  · refine ⟨⟨N-k,by omega⟩,?_⟩
    rw [abs_of_nonpos hx] at hl hu
    simp only [value,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Nat.cast_sub hk,
      sub_right_comm (N:ℝ) (k:ℝ) (N:ℝ),sub_self,zero_sub,neg_div,abs_neg,abs_of_nonpos hx,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ k/N)]
    rw [abs_le,div_le_iff₀ hn]
    refine ⟨hl,?_⟩
    constructor <;> field_simp <;> linarith

theorem in_ball (N : ℕ) (i : Fin (size N)) :
    ∑ k, (point N i k : ℝ) ^ 2 ≤ 1 := by
  unfold point
  split
  · rename_i h
    exact_mod_cast h
  · simp

theorem near (hN : 0 < N) (u : Dir) :
    ∃ i : Fin (size N), ∀ k, |u.val k - (point N i k : ℝ)| ≤ 1/N := by
  choose f hf he using fun k => truncate hN (coordinate u k)
  let i : Fin (size N) := finFunctionFinEquiv f
  have e (k) : raw N i k = value N (f k) := by simp [raw,i]
  have ht : ∑ k, (raw N i k : ℝ) ^ 2 ≤ 1 := by
    rw [← u.property]
    exact Finset.sum_le_sum fun k _ => by rw [e]; exact sq_le_sq.mpr (hf k)
  have hq : ∑ k, raw N i k ^ 2 ≤ 1 := by exact_mod_cast ht
  refine ⟨i,fun k => ?_⟩
  rw [point,if_pos hq,e]
  exact he k

theorem short (N : ℕ) (i : Fin (size N)) (k : Fin 3) :
    |(point N i k : ℝ)| ≤ 1 := by
  have h := (Finset.single_le_sum (s := Finset.univ) (f := fun j => (point N i j : ℝ) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)).trans (in_ball N i)
  exact abs_le.mpr (by constructor <;> nlinarith)

theorem radial (x : Fin 3 → ℝ) (h : ∑ i, x i ^ 2 ≤ 1) :
    ∃ (a : Dir) (r : ℝ), |r| ≤ 1 ∧ ∀ i, x i = r * a.val i := by
  let r := Real.sqrt (∑ i, x i ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e : r ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (by positivity)
  rcases hr.eq_or_lt with h0|hp
  · refine ⟨⟨![1,0,0],by simp [Fin.sum_univ_succ]⟩,0,by simp,fun i => ?_⟩
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [zero_mul]
    nlinarith
  have hdir : ∑ i, (x i / r)^2 = 1 := by
    simp_rw [div_pow,← Finset.sum_div,← e]
    exact div_self (by positivity)
  refine ⟨⟨fun i => x i / r,hdir⟩,r,?_,fun i => ?_⟩
  · rw [abs_of_nonneg hr]
    exact Real.sqrt_le_one.mpr h
  · exact (mul_div_cancel₀ _ hp.ne').symm

def realGram (N : ℕ) : Table (size N) (size N) := fun i j => gram N i j

theorem grid_le {F : Table (size N) (size N) →ₗ[ℝ] ℝ} (hf : Valid F) :
    F (realGram N) ≤ K := by
  choose a r hr he using fun i => radial _ (in_ball N i)
  let G : Table (size N) (size N) →ₗ[ℝ] ℝ := {
    toFun := fun X => F (fun i j => (r i * r j) * X i j)
    map_add' := by intro X Y; rw [← map_add]; congr 1; ext; simp [mul_add]
    map_smul' := by intro c X; rw [← map_smul]; congr 1; ext; simp [mul_left_comm] }
  have hb (s : Fin (size N) → Bool) (i) : |r i * bit (s i)| ≤ 1 := by
    rw [abs_mul]
    cases s i <;> simpa [bit] using hr i
  have hg : Valid G := by
    intro s
    have h := box hf _ _ (hb s.1) (hb s.2)
    convert h using 1
    change F _ = _
    congr 1
    ext
    simp [vertex,product]
    ring
  refine le_csSup scores_bounded ⟨_,_,a,a,G,hg,?_⟩
  change F _ = _
  congr 1
  ext i j
  simp only [dots,realGram,gram,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum,he]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem error_product {F : Table m n →ₗ[ℝ] ℝ} (hf : Valid F) (hN : 0 < N)
    (a c : Fin m → ℝ) (b d : Fin n → ℝ)
    (hac : ∀ i, |a i - c i| ≤ 1/N) (hbd : ∀ j, |b j - d j| ≤ 1/N)
    (hc : ∀ i, |c i| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    F (product a b) ≤ F (product c d) + 2/N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have e (x y : ℝ) (h : |x-y| ≤ 1/N) : |(N:ℝ) * (x-y)| ≤ 1 := by
    rw [abs_mul,abs_of_pos hn,mul_comm]
    exact (le_div_iff₀ hn).mp h
  have h := box hf _ _ (fun i => e _ _ (hac i)) hb
  have k := box hf _ _ hc (fun j => e _ _ (hbd j))
  have s : (N:ℝ) • (product a b - product c d) =
      product (fun i => (N:ℝ) * (a i-c i)) b + product c (fun j => (N:ℝ) * (b j-d j)) := by
    ext; simp [product]; ring
  have t := congrArg F s
  rw [map_smul,map_sub,smul_eq_mul,map_add] at t
  rw [← sub_le_iff_le_add',le_div_iff₀ hn]
  nlinarith

theorem reduce (hN : 0 < N) {C : ℝ}
    (H : ∀ F : Table (size N) (size N) →ₗ[ℝ] ℝ, Valid F → F (realGram N) ≤ C) :
    K ≤ C + 6/N := by
  refine csSup_le ⟨_,one_score⟩ ?_
  rintro _ ⟨m,n,a,b,F,hf,rfl⟩
  choose p hp using fun i => near hN (a i)
  choose q hq using fun j => near hN (b j)
  let G : Table (size N) (size N) →ₗ[ℝ] ℝ := {
    toFun := fun X => F (fun i j => X (p i) (q j))
    map_add' := fun X Y => map_add F _ _
    map_smul' := fun c X => map_smul F _ _ }
  have hg : Valid G := fun s => hf (s.1 ∘ p,s.2 ∘ q)
  let D := fun k => product (fun i => (a i).val k) (fun j => (b j).val k)
  let E := fun k => product (fun i => (point N (p i) k : ℝ)) (fun j => (point N (q j) k : ℝ))
  have hd : dots a b = ∑ k, D k := by ext; simp [D,dots,product,Finset.sum_apply]
  have he : G (realGram N) = F (∑ k, E k) := by
    change F _ = _
    congr 1
    ext
    simp [E,realGram,gram,product,Finset.sum_apply]
  have h := H G hg
  rw [he,map_sum] at h
  rw [hd,map_sum]
  calc
    _ ≤ ∑ k, (F (E k) + 2/N) := Finset.sum_le_sum fun k _ =>
      error_product hf hN _ _ _ _ (fun i => hp i k) (fun j => hq j k)
        (fun i => short N (p i) k) (fun j => coordinate (b j) k)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      exact add_le_add h (by apply le_of_eq; ring)

end
end Theory.BellGrid
