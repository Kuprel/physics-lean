import math.ChargeWindows

/-!
# An exact joint charge sector captures the exponential rate

Doubled charges are integral. At radius at most one there are at most
(10 N² + 1)⁵ candidate five-tuples. This step uses no smoothing, ensemble
equivalence, or assumption on variation of adjacent multiplicities.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} (Q : ∀ N, B N → QuantumNumbers)

def mult (N : ℕ) (q : QuantumNumbers) := Nat.card {v // Q N v = q}

def box (N : ℕ) : Finset QuantumNumbers :=
  Fintype.piFinset (fun _ : Fin 5 => Finset.Icc (-5*(N:ℤ)^2) (5*(N:ℤ)^2))

def cost (N : ℕ) := (10*N^2+1)^5

theorem card_box (N : ℕ) : (box N).card = cost N := by
  rw [box,Fintype.card_piFinset_const,Int.card_Icc,cost]
  congr 1
  rw [show 5*(N:ℤ)^2 + 1 - -5*(N:ℤ)^2 = ((10*N^2+1 : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

variable {Q} {N : ℕ} {δ : ℝ}

theorem inside (n : 2 ≤ N) (u : δ ≤ 1) {q : QuantumNumbers} (a : window N δ q) :
    q ∈ box N := by
  have t : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨l,r⟩ := abs_le.mp ((a i).trans u)
  have h : (0:ℝ) ≤ density i ∧ density i ≤ 3/2 := by unfold AdSCharges.density; split <;> norm_num
  have lo : -2 ≤ (q i:ℝ)/(2*(N:ℝ)^2) := by linarith only [h.1,l]
  have hi : (q i:ℝ)/(2*(N:ℝ)^2) ≤ 5/2 := by linarith only [h.2,r]
  have v : (0:ℝ) < 2*(N:ℝ)^2 := by positivity
  apply Finset.mem_Icc.mpr
  suffices -5*(N:ℝ)^2 ≤ q i ∧ (q i:ℝ) ≤ 5*(N:ℝ)^2 by exact_mod_cast this
  constructor
  · nlinarith only [(le_div_iff₀ v).mp lo,sq_nonneg (N:ℝ)]
  · linarith only [(div_le_iff₀ v).mp hi]

theorem sector_card (f : localFinite Q) (n : 2 ≤ N) (u : 0 < δ)
    {q : QuantumNumbers} (a : window N δ q) :
    mult Q N q = ((members f n u).filter fun v => Q N v = q).card := by
  apply Nat.subtype_card
  intro x
  rw [Finset.mem_filter,mem_members]
  exact ⟨And.right,fun e => ⟨e.symm ▸ a,e⟩⟩

theorem sector_le (f : localFinite Q) (n : 2 ≤ N) (u : 0 < δ)
    {q : QuantumNumbers} (a : window N δ q) : mult Q N q ≤ count Q N δ := by
  rw [sector_card f n u a,← card_members f n u]
  exact Finset.card_filter_le _ _

theorem peak (f : localFinite Q) (n : 2 ≤ N) (u : 0 < δ) (d : δ ≤ 1)
    (p : 0 < count Q N δ) :
    ∃ q, window N δ q ∧ count Q N δ ≤ cost N * mult Q N q := by
  let s := members f n u
  let w := s.image (Q N)
  have a (q) (hq : q ∈ w) : window N δ q := by
    obtain ⟨v,b,rfl⟩ := Finset.mem_image.mp hq
    exact (mem_members f n u v).mp b
  have e : s.card = count Q N δ := card_members f n u
  have c : w.card ≤ cost N := by
    rw [← card_box]
    exact Finset.card_le_card (fun q hq => inside n d (a q hq))
  obtain ⟨q,hq,k⟩ := Finset.exists_max_image w (mult Q N)
    ((Finset.card_pos.mp (e.symm ▸ p : 0 < s.card)).image _)
  refine ⟨q,a q hq,?_⟩
  calc
    count Q N δ = ∑ z ∈ w, (s.filter fun v => Q N v = z).card :=
      e.symm.trans (Finset.card_eq_sum_card_image _ _)
    _ ≤ ∑ _z ∈ w, mult Q N q := Finset.sum_le_sum (fun z hz =>
      (sector_card f n u (a z hz)).symm.le.trans (k z hz))
    _ = w.card * mult Q N q := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ c

theorem cheap {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ N in atTop, (cost N:ℝ) < growth ε N := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (65/ε))),eventually_ge_atTop 1] with N n p
  have k : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have m := zero_lt_one.trans_le k
  have v := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp n) m
  rw [growth,cost]
  push_cast
  calc
    _ ≤ (11*(N:ℝ)^2)^5 := pow_le_pow_left₀ (by positivity) (by nlinarith only [k]) _
    _ < _ := by
      rw [← log_lt_iff_lt_exp (by positivity),log_pow,log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      linarith only [v,log_le_self m.le,k,log_le_self (by norm_num : (0:ℝ) ≤ 11)]


/-- The lower bound only needs one exact five-tuple per rank. The upper
bound must hold for every tuple in the same window. -/
def sectorLaw (Q : ∀ N, B N → QuantumNumbers) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ δ ∈ Ioo (0:ℝ) d,
    ∀ᶠ N in atTop,
      (∃ q, window N δ q ∧ growth (entropy-ε) N < mult Q N q) ∧
      (∀ q, window N δ q → (mult Q N q:ℝ) < growth (entropy+ε) N)

theorem exact_sectors : adsBlackHoleDegeneracy Q ↔ localFinite Q ∧ sectorLaw Q := by
  rw [counting]
  apply and_congr_right
  intro f
  constructor
  · intro l ε e
    obtain ⟨d,r,p⟩ := l (ε/2) (half_pos e)
    refine ⟨min d 1,lt_min r one_pos,fun δ u => ?_⟩
    obtain ⟨a,b⟩ := lt_min_iff.mp u.2
    filter_upwards [eventually_ge_atTop 2,p δ ⟨u.1,a⟩,cheap (half_pos e)] with N n h k
    have c := (growth_pos _ _).trans h.1
    obtain ⟨q,w,z⟩ := peak f n u.1 b.le (by exact_mod_cast c)
    refine ⟨⟨q,w,?_⟩,fun y t => ?_⟩
    · by_contra! g
      have m : (count Q N δ:ℝ) ≤ (cost N:ℝ) * (mult Q N q:ℝ) := by exact_mod_cast z
      apply h.1.not_ge
      refine m.trans ((mul_le_mul k.le g (by positivity) (growth_pos _ _).le).trans_eq ?_)
      rw [← growth_add,show ε/2+(entropy-ε) = entropy-ε/2 by ring]
    · have o : (mult Q N y:ℝ) ≤ count Q N δ := by exact_mod_cast sector_le f n u.1 t
      exact (o.trans_lt h.2).trans_le (growth_le (by linarith) _)
  intro l ε e
  obtain ⟨d,r,p⟩ := l (ε/2) (half_pos e)
  refine ⟨min d 1,lt_min r one_pos,fun δ u => ?_⟩
  obtain ⟨a,b⟩ := lt_min_iff.mp u.2
  filter_upwards [eventually_ge_atTop 2,p δ ⟨u.1,a⟩,cheap (half_pos e)] with N n h k
  obtain ⟨⟨q,w,g⟩,z⟩ := h
  have o : (mult Q N q:ℝ) ≤ count Q N δ := by exact_mod_cast sector_le f n u.1 w
  have lower := g.trans_le o
  refine ⟨(growth_le (by linarith) _).trans_lt lower,?_⟩
  obtain ⟨y,t,v⟩ := peak f n u.1 b.le (by exact_mod_cast ((growth_pos _ _).trans lower))
  have m : (count Q N δ:ℝ) ≤ (cost N:ℝ) * (mult Q N y:ℝ) := by exact_mod_cast v
  apply m.trans_lt
  have l := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos k.le (z y t) (by positivity) (growth_pos _ _)
  rwa [← growth_add,show ε/2+(entropy+ε/2) = entropy+ε by ring] at l


end
end Theory.ChargeGrowth
