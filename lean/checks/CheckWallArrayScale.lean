import checks.CheckWallSeedEquivalence

/-!
# A sufficient response at each site of an array

The array has L² observables with L unit shifts of each. Summing
the responses saves one power of time in the squared signal.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences SideMirror UnsolvedTargets UnsolvedTargets.Infrared
open Real RadialEnergy

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {R : ℝ → ℝ} {c δ α B : ℝ} {k J : ℕ}

theorem prescribed_lower (k n : ℕ) :
    4*(k:ℝ)^2*stamp n ≤ ((2*prescribed k n:ℕ):ℝ)^2 := by
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (√(stamp n))) 2
  rw [Real.sq_sqrt (stamp_pos n).le] at a
  rw [prescribed,WallScale.width]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (k:ℝ))]

def spectralArray (R : ℝ → ℝ) (k J : ℕ) (α B : ℝ) (x : Box) : Prop := by
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let w := prescribed k x.1
  let L := 2*w
  let T := half C b.2 m
  let z := M.gridStep b i.property 1
  let σ := Equiv.swap timeAxis i.val
  let l := C.period m * C.denominator b.2
  let β := C.beta b.2 m
  exact ∃ y : Site l, ∃ D : Fin (L^2) → C(Configuration G.val l,ℂ),
    (∀ u, Reads (patch σ y (w*(C.denominator b.2).val) T) (D u)) ∧
    arrayBound C.haar β z (fun u => (D u).comp (frame σ G.val y)) L B ∧
    ∀ u, α*√(R (stamp x.1)/(stamp x.1)^5) ≤
      cross (sample C.haar β z (M.singleInsertion b x.1)
        ((D u).comp (frame σ G.val y))) L (J*L) 0

theorem array_price {t r L A : ℝ} (a : 0 < α) (b : 0 < B) (p : 0 < t) (q : 0 < r)
    (u : 4*(k:ℝ)^2*t ≤ L^2) (h : L^2 * (α*√(r/t^5)) ≤ A) :
    4*(k:ℝ)^2*α^2/B*(r/t^4)*(L^2*B) ≤ A^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  rw [mul_pow,mul_pow α,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg L)]

theorem spectral_array_seed (h : Energy.Scale M R c) (p : 0 < k) (a : 0 < α) (b : 0 < B)
    {x : Box} (w : M.spectralArray i R k J α B x) :
    M.spectralSeed i R k J (4*(k:ℝ)^2*α^2/B) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  obtain ⟨y,D,u,v,q⟩ := w
  let L := 2*prescribed k x.1
  have pos : 0 < L := Nat.mul_pos (by decide) (WallScale.positive p (stamp_pos x.1))
  let σ := Equiv.swap timeAxis i.val
  let F := fun j => (D j).comp (frame σ G.val y)
  have ev := even_period M.data.trajectory x.2.2 (M.data.periods x.2.1)
  have wall : ∀ j, OnWalls (half M.run.family x.2.2 (M.data.periods x.2.1)) (F j) :=
    fun j => ((patch_mem _ _).mp (u j)).2
  refine ⟨y,∑ j, D j,?_,((L^2:ℕ):ℝ)*B,by positivity,?_,?_⟩
  · intro U V e
    simp only [ContinuousMap.sum_apply,fun j => u j U V e]
  · rw [show (∑ j, D j).comp (frame σ G.val y) = ∑ j, F j from
      ContinuousMap.ext (fun U => by simp only [F,ContinuousMap.comp_apply,ContinuousMap.sum_apply])]
    exact array_cost _ _ _ F ev wall v
  rw [show (∑ j, D j).comp (frame σ G.val y) = ∑ j, F j from
    ContinuousMap.ext (fun U => by simp only [F,ContinuousMap.comp_apply,ContinuousMap.sum_apply]),
    array_response _ _ _ F ev wall,Nat.cast_pow]
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => q j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at z
  exact array_price a b (stamp_pos _) (h.pos _ (by unfold stamp; linarith))
    (prescribed_lower k x.1) z

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.prescribed_lower
#print axioms WilsonPublicCheck.MatchedModel.spectralArray
#print axioms WilsonPublicCheck.MatchedModel.array_price
#print axioms WilsonPublicCheck.MatchedModel.spectral_array_seed
