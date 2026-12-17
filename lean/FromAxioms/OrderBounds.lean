import FromAxioms.OrderFactor

/-!
# Uniform estimates at a closing time gap

No power of the central gap enters these estimates. Strong continuity
of time evolution is enough at its real boundary.
-/
namespace FromAxioms.OrderCut
open Complex Function Filter Topology
open SectionDecay (Times Profiles)
open ScalarHamiltonian (K)
open ComplexClock (E)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open OrderHalf (half)
open scoped InnerProductSpace
noncomputable section
variable (c : OrderCut) {t : ℝ} {ht : Weak t} (A : Model ht)

theorem factor_growth :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (r : Times c.size) (g : Profiles c.size) (y δ : ℝ),
      0 < y → y ≤ 2 → ‖c.factor A r y δ g‖ * y^d ≤
        B*(1+‖r‖)^d * ∏ i, ‖g i‖ := by
  obtain ⟨a,B,h,v⟩ := OrderHalf.growth A c.m
  obtain ⟨b,C,j,w⟩ := OrderHalf.growth A c.n
  refine ⟨a+b,B*C,mul_nonneg h j,fun r g y δ p u => ?_⟩
  let L := half A (c.left r) y (c.left g)
  let R := half A (c.right r) y (c.right g)
  have e : ‖c.factor A r y δ g‖ ≤ ‖L‖ * ‖R‖ :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (SliceSplit.contract A _ R) (norm_nonneg L))
  have q₁ : ‖L‖ * y^a ≤ B*(1+‖r‖)^a * ∏ i, ‖g (c.l i)‖ := by
    refine (v (c.left r) (c.left g) y p u).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => norm_nonneg (c.left g i))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (c.left_norm r)) _) h
  have q₂ : ‖R‖ * y^b ≤ C*(1+‖r‖)^b * ∏ i, ‖g (c.r i)‖ := by
    refine (w (c.right r) (c.right g) y p u).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => norm_nonneg (c.right g i))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (c.right_norm r)) _) j
  refine (mul_le_mul_of_nonneg_right e (pow_pos p _).le).trans ?_
  rw [pow_add,pow_add,mul_mul_mul_comm ‖L‖,← c.prod (fun i => ‖g i‖)]
  refine (mul_le_mul q₁ q₂ (by positivity) (by positivity)).trans_eq ?_
  ring

theorem evolve_cont : Continuous (fun p : ℂ × K A => E A p.1 p.2) := by
  refine HeatInsertions.variable_vector (A := fun p : ℂ × K A => ⇑(E A p.1))
    (fun x u v => ?_) (fun v => (ComplexClock.cont A v).comp continuous_fst) continuous_snd
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact SliceSplit.contract A _ _

theorem central_cont : Continuous (fun p : Times c.size × ℝ => c.central p.1 p.2) := by
  unfold central
  fun_prop

theorem factor_cont {X : Type} [TopologicalSpace X] {x : X}
    {r : X → Times c.size} {s d : X → ℝ} (a : ContinuousAt r x)
    (b : ContinuousAt s x) (e : ContinuousAt d x) (p : 0 < s x) (g : Profiles c.size) :
    ContinuousAt (fun u => c.factor A (r u) (s u) (d u) g) x := by
  have L : Continuous (c.left (α := ℝ)) := continuous_pi fun i => continuous_apply (c.l i)
  have R : Continuous (c.right (α := ℝ)) := continuous_pi fun i => continuous_apply (c.r i)
  have j := OrderHalf.cont A (L.continuousAt.comp a) b p (c.left g)
  have k := OrderHalf.cont A (R.continuousAt.comp a) b p (c.right g)
  have z : ContinuousAt (fun u => c.central (r u) (d u)) x :=
    c.central_cont.continuousAt.comp (x := x) (f := fun u => (r u,d u)) (a.prodMk e)
  have w := (evolve_cont A).continuousAt.comp (x := x)
    (f := fun u => (c.central (r u) (d u),half A (c.right (r u)) (s u) (c.right g))) (z.prodMk k)
  have h := j.inner (𝕜 := ℂ) w
  exact h

theorem continuous_gap (r : Times c.size) {y : ℝ} (p : 0 < y) (g : Profiles c.size) :
    Continuous (fun δ => c.factor A r y δ g) :=
  continuous_iff_continuousAt.mpr fun _ => c.factor_cont A continuousAt_const
    continuousAt_const continuousAt_id p g

theorem partial_cont (r : Times c.size) {y : ℝ} (p : 0 < y) (δ : ℝ) :
    Continuous (c.factor A r y δ) := by
  have L : Continuous (c.left (α := SliceMaps.Spatial)) :=
    continuous_pi fun i => continuous_apply (c.l i)
  have R : Continuous (c.right (α := SliceMaps.Spatial)) :=
    continuous_pi fun i => continuous_apply (c.r i)
  have a (n : ℕ) (u : Times (n+1)) : Continuous (half A u y) :=
    map_continuous (SliceMaps.operator A OrderHalf.label (TimeGaps.below u p))
  exact ((a _ _).comp L).inner ((E A _).continuous.comp ((a _ _).comp R))

end
end FromAxioms.OrderCut
