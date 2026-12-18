import math.WilsonTurning

/-!
# Selecting simultaneous departures from the identity

Each of k positions comes with a menu of linear maps. Suppose each
vector is detected at strength ε by some option at each position.
If k is at least the dimension, a single choice at each position
detects all vectors at strength ε / 3^k. Taking the largest pivot
keeps the loss independent of ε.
-/

set_option autoImplicit false

namespace Theory.WilsonWalk
noncomputable section
open scoped InnerProductSpace Classical
open Finset

variable {E J I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype J] [Nonempty J]
  {ε : ℝ} {k : ℕ}


omit [FiniteDimensional ℝ E] in
theorem split_pivot (S : Submodule ℝ E) (u : E) (hu : u ∈ S) (A : E →ₗ[ℝ] E)
    (p : 0 < ‖A u‖) :
    ∃ T : Submodule ℝ E, T < S ∧ ∀ v ∈ S, ∃ t : ℝ, v - t • u ∈ T ∧
      |t| * ‖A u‖ ≤ ‖A v‖ := by
  let f := (innerₗ E (A u)).comp A
  have q : f u = ‖A u‖ ^ 2 := real_inner_self_eq_norm_sq _
  have z : 0 < f u := q.symm ▸ sq_pos_of_pos p
  refine ⟨S ⊓ LinearMap.ker f,lt_of_le_not_ge inf_le_left ?_,?_⟩
  · intro e
    exact z.ne' (LinearMap.mem_ker.mp (show u ∈ LinearMap.ker f from (e hu).2))
  intro v h
  let t := f v / f u
  have a : t * f u = f v := div_mul_cancel₀ _ z.ne'
  refine ⟨t,⟨S.sub_mem h (S.smul_mem t hu),LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,a,sub_self]
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,← sq,← q,← abs_of_pos z,← abs_mul,a,mul_comm ‖A v‖]
  exact abs_real_inner_le_norm _ _

def Detects (A : I → J → E →ₗ[ℝ] E) (S : Submodule ℝ E) (s : Finset I) (ε : ℝ) :=
  ∃ σ : I → J, ∀ v ∈ S, ∀ b : ℝ, 0 ≤ b →
    (∀ i ∈ s, ‖A i (σ i) v‖ ≤ b) → ε * ‖v‖ ≤ 3 ^ s.card * b

theorem select_maps (A : I → J → E →ₗ[ℝ] E) (p : 0 < ε)
    (a : ∀ i v, ∃ j, ε * ‖v‖ ≤ ‖A i j v‖)
    (S : Submodule ℝ E) (s : Finset I) (b : Module.finrank ℝ S ≤ s.card) :
    Detects A S s ε := by
  induction s using Finset.strongInductionOn generalizing S with
  | _ s ih =>
    by_cases e : S = ⊥
    · refine ⟨fun _ => Classical.arbitrary J,?_⟩
      intro v h y z _
      have eq := (Submodule.mem_bot ℝ).mp (e ▸ h)
      rw [eq,norm_zero,mul_zero]
      positivity
    obtain ⟨u,r,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
    have t : 0 < s.card := lt_of_lt_of_le
      (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp e)) b
    obtain ⟨⟨i,j⟩,m,d⟩ := exists_max_image (s ×ˢ univ)
      (fun l : I × J => ‖A l.1 l.2 u‖) ((card_pos.mp t).product univ_nonempty)
    have q : i ∈ s := (mem_product.mp m).1
    have best (l) (o : l ∈ s) (k) : ‖A l k u‖ ≤ ‖A i j u‖ :=
      d (l,k) (mem_product.mpr ⟨o,mem_univ _⟩)
    obtain ⟨l,hl⟩ := a i u
    have hit := hl.trans (best i q l)
    obtain ⟨T,g,re⟩ := split_pivot S u r (A i j)
      ((mul_pos p (norm_pos_iff.mpr n)).trans_le hit)
    have L := Submodule.finrank_lt_finrank_of_lt g
    have size := card_erase_add_one q
    obtain ⟨σ,hσ⟩ := ih (s.erase i) (erase_ssubset q) T (by omega)
    refine ⟨Function.update σ i j,?_⟩
    intro v h y z B
    obtain ⟨t,ht,c⟩ := re v h
    have y0 : |t| * ‖A i j u‖ ≤ y := c.trans (by simpa using B i q)
    have y1 : ε * ‖t • u‖ ≤ y := by
      rw [norm_smul,Real.norm_eq_abs,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hit (abs_nonneg _)).trans y0
    have y2 : ε * ‖v - t • u‖ ≤ 3 ^ (s.erase i).card * (2*y) := by
      apply hσ _ ht _ (by positivity)
      intro l o
      obtain ⟨a',c'⟩ := mem_erase.mp o
      have u' := B l c'
      rw [Function.update_of_ne a'] at u'
      rw [map_sub,two_mul]
      apply (norm_sub_le _ _).trans (add_le_add u' ?_)
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (best l c' _) (abs_nonneg _)).trans y0
    have y3 : ‖v‖ ≤ ‖v-t • u‖ + ‖t • u‖ := by
      simpa using norm_add_le (v-t • u) (t • u)
    apply (mul_le_mul_of_nonneg_left y3 p.le).trans
    rw [mul_add,← size,pow_succ]
    have one : (1:ℝ) ≤ 3 ^ (s.erase i).card := one_le_pow₀ (by norm_num)
    nlinarith only [y1,y2,mul_le_mul_of_nonneg_right one z]


theorem simultaneous [Fintype I] [Nonempty I] (A : I → J → E →ₗ[ℝ] E)
    (p : 0 < ε) (a : ∀ i v, ∃ j, ε * ‖v‖ ≤ ‖A i j v‖)
    (h : Module.finrank ℝ E ≤ Fintype.card I) :
    ∃ σ : I → J, ∀ v : E, ∃ i, (ε / 3^Fintype.card I) * ‖v‖ ≤ ‖A i (σ i) v‖ := by
  obtain ⟨σ,q⟩ := select_maps A p a ⊤ univ (by simpa only [finrank_top,card_univ])
  refine ⟨σ,fun v => ?_⟩
  obtain ⟨i,_,t⟩ := exists_max_image univ (fun i => ‖A i (σ i) v‖) univ_nonempty
  have b := q v Submodule.mem_top _ (norm_nonneg _) t
  rw [card_univ,mul_comm (3 ^ Fintype.card I : ℝ)] at b
  exact ⟨i,by rwa [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]⟩


end
end Theory.WilsonWalk
