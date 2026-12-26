import math.Lovelock

/-!
# The contracted Bianchi identity on free Taylor data

The converse to the four-dimensional local classification needs
conservation for every array of third derivatives. No realization
by a metric field is assumed. Pair the two orders of summation so
the third-derivative symmetries do all the cancellation.
-/
namespace Theory.Lovelock
noncomputable section

theorem jet_symmetry (q : Jet) (j l : Idx) : einstein q j l = einstein q l j := by
  have h (i : Idx) : riemann q i j i l = riemann q i l i j := by
    rw [riemann_formula,riemann_formula,q.property.1 j i i l,q.property.1 l i i j,
      q.property.1 j l i i,q.property.2 i i j l,q.property.2 i l j i,q.property.2 i j l i]
    ring
  have he : eta j l = eta l j := by rw [← inner_axis,← inner_axis,inner_comm]
  simp only [einstein,ricci,h,he]

theorem jet_pair {r : Idx → Jet} (hr : Third r) (j i a : Idx) :
    riemann (r i) a j a i + riemann (r a) i j i a = riemann (r j) a i a i := by
  rw [riemann_formula,riemann_formula,riemann_formula]
  have shift (v w k l m : Idx) :
      (r k).val v w l m = (r l).val v w m k :=
    ((r k).property.2 _ _ _ _).trans (hr k v w m l)
  rw [shift a i i j a,shift i a a j i,shift a a i j i,shift i i a j a,
    shift j a i a i,shift j i a i a,(r j).property.1 i a i a,
    (r j).property.2 a i i a,(r j).property.1 i a a i]
  ring

theorem jet_bianchi {r : Idx → Jet} (hr : Third r) (j : Idx) :
    ∑ i, sign i * ricci (r i) j i = scalar (r j) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),mul_two]
  simp only [scalar,ricci,Finset.mul_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← jet_pair hr j i a]
  ring

theorem jet_conservation {r : Idx → Jet} (hr : Third r) (j : Idx) :
    ∑ i, sign i * einstein (r i) j i = 0 := by
  simp only [einstein,mul_sub,Finset.sum_sub_distrib,jet_bianchi hr,eta,mul_ite,mul_zero,
    ite_div,zero_div,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← mul_div_assoc,mul_left_comm,sign_sq,mul_one,sub_self]

theorem cubic_cancellation (q p : Jet) (C : Array4) (hc : Cubic C)
    (e : ∀ a b c d, p.val a b c d = q.val a b c d + C a b c d + C b a c d)
    (i j k l : Idx) : riemann p i j k l = riemann q i j k l := by
  simp only [riemann_formula,e]
  rw [hc.1 i l j k,hc.2 i j l k,← hc.1 i k j l,
    hc.1 j k i l,hc.2 j i k l,← hc.1 j l i k,hc.1 l i j k,hc.1 k j i l]
  ring

end
end Theory.Lovelock
