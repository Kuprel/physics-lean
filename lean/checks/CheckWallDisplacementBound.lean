import checks.CheckWallErrors
import checks.CheckSlabRaw

/-!
# Control of a sum by the single-step change

Approximate a sum of N consecutive translates by N times the first
vector. This argument takes place in the time reflection form and
applies before any limit.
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

variable {g : GaugeGroup} {l : ℕ+} {T N : ℕ} {f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {B η : ℝ}

theorem family_cost (h : l.val = 2*T) (A : Fin N → C(Configuration g l,ℂ))
    (v : ∀ i, InSlab T (A i)) (b : ∀ i, rp ν β (A i) (A i) ≤ B) :
    rp ν β (∑ i, A i) (∑ i, A i) ≤ (N:ℝ)^2*B := by
  have m (i : Fin N) : rp ν β (A i) (∑ j, A j) ≤ (N:ℝ)*B := by
    rw [rp,reflect_swap ν l β]
    change rp ν β (∑ j, A j) (A i) ≤ _
    rw [rp_sum]
    have k (j : Fin N) : rp ν β (A j) (A i) ≤ B := by
      linarith only [cross_at_most ν β h (v i) (v j),b i,b j]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => k j)
  rw [rp_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc]
    using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => m j)

theorem shifted_cost (h : l.val = 2*T) (v : InSlab T f) (N : ℕ) :
    rp ν β ((N:ℝ) • f - collect z N f) ((N:ℝ) • f - collect z N f) ≤
      (N:ℝ)^2*((N:ℝ)^2*rp ν β (gradient f z) (gradient f z)) := by
  let a := fun i : Fin N => f - copiesAt z f i.val
  have k : ∑ i, a i = (N:ℝ) • f - collect z N f := by
    simp only [a,Finset.sum_sub_distrib,collect,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  rw [← k]
  have w : InSlab T (gradient f z) := v.sub (half_move z v)
  apply family_cost ν β h a (fun _ => v.sub (half_copies z v _))
  intro i
  have u := sum_cost ν β z h w i.val
  rw [collect_gradient] at u
  exact u.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast i.isLt.le) 2)
    (reflection_positive ν β h _ w))

theorem scaled_copies (k : ℕ) (r : ℝ) (f : C(Configuration g l,ℂ)) :
    copiesAt z (r • f) k = r • copiesAt z f k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun u => moved u z) ih

theorem window_error (h : l.val = 2*T) (v : InSlab T f)
    (p : 0 < η)
    (r : (N:ℝ)^2*rp ν β (gradient f z) (gradient f z) ≤ η^2*rp ν β f f) (k : ℕ) :
    |(N:ℝ)^2*rp ν β f (copiesAt z f k) -
      rp ν β (collect z N f) (copiesAt z (collect z N f) k)| ≤
        4*η*((N:ℝ)^2*rp ν β f f) := by
  have e := (shifted_cost ν β z h v N).trans (mul_le_mul_of_nonneg_left r (sq_nonneg _))
  rw [mul_left_comm _ (η^2)] at e
  have y : 0 ≤ (N:ℝ)^2*rp ν β f f :=
    mul_nonneg (sq_nonneg (N:ℝ)) (reflection_positive ν β h _ v)
  have b : rp ν β ((N:ℝ) • f) ((N:ℝ) • f) = (N:ℝ)^2*rp ν β f f := by
    unfold rp
    rw [scale_left,scale_right,sq,mul_assoc]
  have q := correlate ν β z h (collected z v N) (in_scale v (N:ℝ)) p e
    ((sum_cost ν β z h v N).trans (by linarith only [y])) (by linarith only [b,y]) k
  rw [scaled_copies] at q
  unfold rp at q ⊢
  rw [scale_left,scale_right,← mul_assoc,← sq] at q
  exact q

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.family_cost
#print axioms WilsonPublicCheck.SideMirror.shifted_cost
#print axioms WilsonPublicCheck.SideMirror.scaled_copies
#print axioms WilsonPublicCheck.SideMirror.window_error
