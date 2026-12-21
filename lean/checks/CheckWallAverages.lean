import checks.CheckWallTranslate

/-!
# Consecutive translates and their prediction error

Summing a spatial gradient gives an exact long difference. Summing
the same number of translates of a predictor incurs at most the
square of that number times its original squared error.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} {T N : ℕ} {f a : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l)

def collect (n : ℕ) (a : C(Configuration g l,ℂ)) :=
  ∑ i : Fin n, copiesAt z a i.val

theorem collected (u : InSlab T a) (n : ℕ) : InSlab T (collect z n a) := by
  intro U V e
  simp only [collect,ContinuousMap.sum_apply,fun i => half_copies z u i U V e]

theorem collected_wall (u : OnWalls T a) (n : ℕ) : OnWalls T (collect z n a) := by
  intro U V e
  simp only [collect,ContinuousMap.sum_apply,fun i => copies_wall z u i U V e]

theorem copies_sub (a f : C(Configuration g l,ℂ)) (n : ℕ) :
    copiesAt z (a-f) n = copiesAt z a n - copiesAt z f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u => moved u z) ih

theorem collect_sub (a f : C(Configuration g l,ℂ)) (n : ℕ) :
    collect z n (a-f) = collect z n a - collect z n f := by
  simp only [collect,copies_sub,Finset.sum_sub_distrib]

theorem collect_gradient (f : C(Configuration g l,ℂ)) (n : ℕ) :
    collect z n (gradient f z) = f - copiesAt z f n := by
  have q (i : ℕ) : copiesAt z (moved f z) i = copiesAt z f (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun u => moved u z) ih
  unfold collect gradient
  simp only [copies_sub,q]
  rw [Fin.sum_univ_eq_sum_range (fun j => copiesAt z f j - copiesAt z f (j+1)),
    Finset.sum_range_sub' (copiesAt z f)]
  rfl

theorem cross_at_most (h : l.val = 2*T) (v : InSlab T f) (u : InSlab T a) :
    2*rp ν β a f ≤ rp ν β a a + rp ν β f f := by
  have e := reflection_positive ν β h _ (u.sub v)
  unfold rp
  rw [sub_left,sub_right,sub_right,reflect_swap ν l β f a] at e
  linarith only [e]

theorem sum_cost (h : l.val = 2*T) (v : InSlab T f) (n : ℕ) :
    rp ν β (collect z n f) (collect z n f) ≤ (n:ℝ)^2*rp ν β f f := by
  let A := fun i : Fin n => copiesAt z f i.val
  have m (i : Fin n) : rp ν β (A i) (collect z n f) ≤ n*rp ν β f f := by
    rw [rp,reflect_swap ν l β]
    change rp ν β (∑ j, A j) (A i) ≤ _
    rw [rp_sum]
    have b (j : Fin n) : rp ν β (A j) (A i) ≤ rp ν β f f := by
      have e := cross_at_most ν β h (half_copies z v i.val) (half_copies z v j.val)
      rw [copies_square,copies_square] at e
      unfold A
      linarith only [e]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => b j)
  change rp ν β (∑ j, A j) (collect z n f) ≤ _
  rw [rp_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc]
    using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => m j)

theorem high_score (h : l.val = 2*T) (v : InSlab T f) (u : OnWalls T a)
    {η : ℝ} (p : 0 < η) (b : η ≤ 1)
    (r : (1-η^2)*rp ν β f f ≤ score (wilsonLaw g l β ν) f a) :
    rp ν β (a-f) (a-f) ≤ η^2*rp ν β f f ∧ rp ν β a a ≤ 4*rp ν β f f := by
  have w := reflection_positive ν β h _ ((in_half u).sub (in_scale v 2))
  have y : 0 ≤ (1-η^2) * rp ν β f f :=
    mul_nonneg (by nlinarith) (reflection_positive ν β h _ v)
  rw [score,wall_rp ν β h u,wall_rp ν β h u] at r
  unfold rp at r y ⊢
  simp only [sub_left,sub_right,scale_left,scale_right,reflect_swap ν l β f a] at w ⊢
  exact ⟨by linarith only [r],by linarith only [r,y,w]⟩

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.collect
#print axioms WilsonPublicCheck.SideMirror.collected
#print axioms WilsonPublicCheck.SideMirror.collected_wall
#print axioms WilsonPublicCheck.SideMirror.copies_sub
#print axioms WilsonPublicCheck.SideMirror.collect_sub
#print axioms WilsonPublicCheck.SideMirror.collect_gradient
#print axioms WilsonPublicCheck.SideMirror.cross_at_most
#print axioms WilsonPublicCheck.SideMirror.sum_cost
#print axioms WilsonPublicCheck.SideMirror.high_score
