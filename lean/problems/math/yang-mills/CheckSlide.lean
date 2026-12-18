import CheckWindow
import math.WilsonSlide

/-!
# A determinant test at two lattice steps

Use only the fourth moments at the two ends of a physical time
interval. By log-convexity these bound every intermediate translate,
including shifts by a fraction of a physical time unit. This permits
testing partition integrals at a fixed separation in lattice units.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Rectangle
open WilsonBootstrap WilsonChain WilsonPurity WilsonHankel Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

theorem later_zero (f : C(Configuration g l,ℂ)) : later 0 f = f := by
  apply ContinuousMap.ext
  intro U
  simp only [later,ContinuousMap.comp_apply,advance_zero]

theorem later_add (a b : ℕ) (f : C(Configuration g l,ℂ)) :
    later b (later a f) = later (a+b) f := by
  apply ContinuousMap.ext
  intro U
  simp only [later,ContinuousMap.comp_apply,advance_add]

theorem later_in {s r : ℕ} (h : L < l.val) (u : s+r ≤ L)
    {f : C(Configuration g l,ℂ)} (v : InSlab s f) : InSlab L (later r f) := by
  intro U V e
  apply v
  rintro ⟨x,i⟩ hx
  change U (x + jump l r,i) = V (x + jump l r,i)
  apply e
  by_cases z : i = timeAxis
  · subst i
    have b := (temporal_closed _ _).mp hx
    rw [temporal_closed,advance_height (by omega)]
    omega
  have b := (spatial_closed _ _ z).mp hx
  rw [spatial_closed _ _ z,advance_height (by omega)]
  omega

set_option backward.isDefEq.respectTransparency false

theorem split_piece (h : L+1 < l.val) (r : 0 < L)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
    {f : C(Configuration g l,ℂ)} (v : InSlab L f) :
    let μ := productLaw l ν
    let w := walk μ (sheet (cube l) timeAxis ν β) 1
    let a := piece ν β L f
    piece ν β (L+1) f = WilsonChain.product μ a w ∧
      piece ν β (L+1) (later 1 f) = WilsonChain.product μ w a := by
  have i := inSlab_one g l 1
  have t : 0 < (1:ℕ) := by decide
  have d : later L (1 : C(Configuration g l,ℂ)) = 1 := by
    apply ContinuousMap.ext
    intro _
    rfl
  dsimp only
  rw [← empty_piece ν β (by omega : 1 < l.val) t,
    piece_add ν β h r t v i,piece_add ν β (by omega : 1+L < l.val) t r i v,
    d,mul_one,one_mul,add_comm L 1]
  exact ⟨rfl,rfl⟩

/-- Bound every translate by the two endpoint moments. No dependence
on the number of intermediate positions occurs in the bound. -/
theorem copies_interval (h : l.val = 4*L)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
    {s n : ℕ} (d : s+n ≤ L) {f : C(Configuration g l,ℂ)} (v : InSlab s f)
    {K : ℝ} (a : copies ν L β f ≤ K) (b : copies ν L β (later n f) ≤ K)
    {j : ℕ} (t : j ≤ n) : copies ν L β (later j f) ≤ K := by
  let F (i : ℕ) := later i f
  have u := quarter_pos h
  have m (i : ℕ) (e : i ≤ n) : InSlab L (F i) :=
    later_in (by omega) (by omega) v
  have c : DiscreteConvex (fun i => copies ν L β (F i)) n := by
    intro i hi
    have x := m i (by omega)
    have y := m (i+1) (by omega)
    have z := m (i+2) hi
    have o : InSlab (L-1) (F (i+1)) := later_in (by omega) (by omega) v
    have r := split_piece (by omega : L-1+1 < l.val) (by omega) ν β o
    dsimp only at r
    rw [show L-1+1 = L by omega,show later 1 (F (i+1)) = F (i+2) from later_add _ _ _] at r
    have e : InSlab L (later 1 (F i)) := (later_add i 1 f).symm ▸ y
    have w := slide_piece ν β h (by decide : 0 < (1:ℕ)) (by omega) x e
    dsimp only at w
    rw [show later 1 (F i) = F (i+1) from later_add _ _ _] at w
    have q := slide_convex (productLaw l ν)
      (walk_adj _ (sheet_adj (cube l) timeAxis ν β) (by decide : 0 < (1:ℕ))) w r.1 r.2
    simp only [secondDiff,copies_piece h ν β x,copies_piece h ν β y,copies_piece h ν β z,
      ← mul_div_assoc,← sub_div,← add_div]
    exact div_nonneg (by linarith only [q]) (partition_positive _ _ _).le
  have m0 : F 0 = f := later_zero f
  exact c.bound (by simpa only [m0] using a) b t



/-- Telescope over lattice steps. The second insertion can be any test
in the opposed slab. -/
theorem steps_bound (h : l.val = 4*L)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
    {s n t : ℕ} (d : s+t*n ≤ L) (p : 0 < t) (u : t < L) (b : Even t)
    {f j : C(Configuration g l,ℂ)} (v : InSlab s f) (i : InSlab L j)
    {K : ℝ} (kp : 0 ≤ K) (a : copies ν L β f ≤ K) (c : copies ν L β (later (t*n) f) ≤ K) :
    ‖∫ U, (later (t*n) f - f) U * j (shifted g (opposite l L) U) ∂wilsonLaw g l β ν‖ ^ 4 ≤
      (n:ℝ)^4 * (16 * K * copies ν L β j * curvature l ν β L t ^ 2) := by
  let μ := wilsonLaw g l β ν
  let J := later (2*L) j
  let A := fun r : ℕ => later (t*r) f
  let q := fun r : ℕ => ∫ U, A r U * J U ∂μ
  have : IsProbabilityMeasure μ := by
    unfold μ
    rw [law_eq]
    exact WilsonResampling.tilt_prob _ _ (WilsonResampling.density_pos _)
  have w (r : ℕ) : Integrable (fun U => A r U * J U) μ :=
    ((A r).continuous.mul J.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e (r m : ℕ) :
      q r - q m = ∫ U, (A r - A m) U * j (shifted g (opposite l L) U) ∂μ := by
    unfold q
    rw [← integral_sub (w r) (w m)]
    simp only [ContinuousMap.sub_apply,sub_mul]
    rfl
  have x : A 0 = f := by simp only [A,mul_zero,later_zero]
  have j0 := copies_nonneg ν h β i
  have m (r : ℕ) (hr : r ≤ n) : InSlab L (A r) :=
    later_in (by omega) (by have := Nat.mul_le_mul_left t hr; omega) v
  have e0 := e n 0
  rw [x] at e0
  change ‖∫ U, (A n - f) U * j (shifted g (opposite l L) U) ∂μ‖ ^ 4 ≤ _
  rw [← e0]
  apply telescope_fourth q (by positivity)
  intro r hr
  have t1 : A (r+1) = later t (A r) := by simp only [A,later_add,Nat.mul_succ]
  have g := m (r+1) hr
  rw [t1] at g
  rw [e,t1]
  apply (shifted_bound h ν β p u b (m r hr.le) g i).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (copies_interval h ν β d v a c (Nat.mul_le_mul_left t hr.le))
      (by norm_num)) j0) (sq_nonneg _)



/-- The increment of size t*n uses the same determinant as an
increment of size t. The fourth-power cost is at most n^4. -/
theorem steps_fourth (h : l.val = 4*L)
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
    {s n t j r : ℕ} (d : s+t*n ≤ L) (p : 0 < t) (u : t < L) (b : Even t)
    (e : L+r = 2*j) (q : j ≤ L)
    {f : C(Configuration g l,ℂ)} (v : InSlab s f)
    (i : InSlab L (later r (later (t*n) f - f)))
    {K : ℝ} (kp : 0 ≤ K) (a : copies ν L β f ≤ K) (c : copies ν L β (later (t*n) f) ≤ K) :
    let x := later (t*n) f - f
    (WilsonPairing.reflect (wilsonLaw g l β ν) (reversal g l) (later j x) (later j x))^4 ≤
      (n:ℝ)^4 * (16 * K * copies ν L β (later r x) * curvature l ν β L t ^ 2) := by
  dsimp only
  rw [opposite_pair ν h β e q]
  have z := steps_bound h ν β d p u b v (i.reversed h) kp a c
  rw [copies_reverse ν h] at z
  have k (x : ℂ) : x.re ^ 4 ≤ ‖x‖ ^ 4 := by
    rw [← abs_of_nonneg (show 0 ≤ x.re ^ 4 by positivity),abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm x) _
  exact (k _).trans z



end Rectangle


end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Rectangle.copies_interval
#print axioms WilsonPublicCheck.Rectangle.steps_bound
#print axioms WilsonPublicCheck.Rectangle.steps_fourth
