import FromAxioms.FieldProducts

/-!
# Growth in the order of a scalar moment

For a product of d signed fields the 2k-th moment costs at most a
constant times (M k)^(d k). Comparing with the largest factor before
taking expectations keeps the exponent linear in the packet length.
-/
namespace FromAxioms.PacketMoments
open BulkDistribution BulkState Finset PowerClustering
open SmearFourth (Weak)
open FieldProducts (Packet)
noncomputable section

theorem gaussian {K : ℝ} (h : 0 ≤ K) (k : ℕ) :
    gauss K (k*2) ≤ (2*K*k)^k := by
  induction k with
  | zero => simp [gauss]
  | succ k ih =>
    rw [Nat.succ_mul,gauss,pow_succ]
    push_cast
    rw [mul_right_comm,mul_comm _ (gauss _ _)]
    refine mul_le_mul (ih.trans ?_) ?_ (by positivity) (by positivity)
    · gcongr
      linarith
    · nlinarith

def variance (f : Test) := (16*size f)*(16*size f+16*size f)

theorem nonneg (f : Test) : 0 ≤ variance f := by
  have := size_pos f
  unfold variance
  positivity

variable {t : ℝ} (ht : Weak t)

theorem single (f : Test) {B : ℝ} (p : 8*variance f ≤ B) (q : 8*variance (-f) ≤ B)
    (k : ℕ) : state ht ((Φ ht f ^ k)^2) ≤ 2*(B*k)^k := by
  have aux (g : Test) (a : 8*variance g ≤ B) : ((2:ℝ)^k)^2 * envelope k g ≤ (B*k)^k := by
    refine (mul_le_mul_of_nonneg_left (gaussian (nonneg g) k) (sq_nonneg _)).trans ?_
    rw [← pow_mul,mul_comm k, pow_mul,← mul_pow]
    apply pow_le_pow_left₀ (by have := nonneg g; positivity)
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) k)]
  apply (BulkDistribution.moments ht f k).trans
  rw [momentBound,mul_add,two_mul]
  exact add_le_add (aux _ p) (aux _ q)

theorem pointwise {d : ℕ} (f : Fin d → ℝ) (k : ℕ) :
    (((∏ i, f i)^k)^2) ≤ 1 + ∑ i, (f i^(d*k))^2 := by
  by_cases b : (univ : Finset (Fin d)).Nonempty
  · obtain ⟨i,hi,h⟩ := exists_max_image univ (fun i => |f i|) b
    have a := prod_le_prod (s := univ) (fun j _ => abs_nonneg (f j)) (g := fun _ => |f i|) h
    rw [prod_const,card_univ,Fintype.card_fin,← Finset.abs_prod] at a
    rw [← sq_abs,abs_pow]
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) a k) 2).trans ?_
    rw [← pow_mul _ d k,← abs_pow,sq_abs]
    exact le_add_of_nonneg_of_le zero_le_one
      (single_le_sum (f := fun j => (f j^(d*k))^2) (fun _ _ => sq_nonneg _) hi)
  simp [Finset.not_nonempty_iff_eq_empty.mp b]

theorem comparison (u : Packet) (k : ℕ) :
    state ht ((FieldProducts.obs ht u ^ k)^2) ≤
      1 + ∑ i, state ht ((Φ ht (u.f i) ^ (u.length*k))^2) := by
  rw [← BulkState.normalized ht,← map_sum,← map_add]
  apply BulkDistribution.mono
  intro n x
  change (algebra ht).val ((FieldProducts.obs ht u ^ k)^2) n x ≤
    (algebra ht).val (1 + ∑ i, (Φ ht (u.f i) ^ (u.length*k))^2) n x
  simp only [FieldProducts.obs,map_pow,map_prod,map_add,map_sum,map_one,Finset.prod_apply,
    Finset.sum_apply,Pi.pow_apply,Pi.add_apply,Pi.one_apply]
  exact pointwise (fun i => (Φ ht (u.f i)).val n x) k

theorem packet (u : Packet) :
    ∃ C M : ℝ, 1 ≤ C ∧ 1 ≤ M ∧ ∀ k : ℕ, 0 < k →
      state ht ((FieldProducts.obs ht u ^ k)^2) ≤ C*(M*k)^(u.length*k) := by
  let w (i : Fin u.length) := 8*variance (u.f i)+8*variance (-(u.f i))
  have b (i) : 0 ≤ w i := add_nonneg (mul_nonneg (by norm_num) (nonneg _))
    (mul_nonneg (by norm_num) (nonneg _))
  let B := ∑ i, w i
  have p := sum_nonneg (s := univ) (f := w) (fun i _ => b i)
  have bp : 0 ≤ B := p
  let M := 1+B*u.length
  have m : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨1+(u.length:ℝ)*2,M,le_add_of_nonneg_right (by positivity),m,fun k hk => ?_⟩
  have q : 1 ≤ M*k := one_le_mul_of_one_le_of_one_le m (by exact_mod_cast hk)
  have e (i : Fin u.length) :
      state ht ((Φ ht (u.f i)^(u.length*k))^2) ≤ 2*(M*k)^(u.length*k) := by
    have a : w i ≤ B := single_le_sum (f := w) (fun j _ => b j) (mem_univ i)
    refine (single ht _ (B := B) (le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (nonneg _))) a) (le_trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (nonneg _))) a) _).trans ?_
    rw [Nat.cast_mul,← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  apply (comparison ht u k).trans
  rw [add_mul,one_mul,mul_assoc]
  apply add_le_add (one_le_pow₀ q)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => e i)

end
end FromAxioms.PacketMoments
