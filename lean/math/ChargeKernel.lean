import math.TraceSmearing

/-!
# The diagonal controls a smeared real quadratic form

Only the symmetric part contributes. Positivity on differences and
sums of two shrinking tests bounds this part at every pair of points.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open TraceHeat
open scoped SchwartzMap
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {K J : X × X → ℝ}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem bounded_sub (h : Bounded K) (j : Bounded J) : Bounded (K-J) := by
  obtain ⟨A,u⟩ := h.bound
  obtain ⟨B,v⟩ := j.bound
  exact ⟨h.regular.sub j.regular,A+B,fun z =>
    (norm_sub_le _ _).trans (add_le_add (u z) (v z))⟩

theorem pair_sub (h : Bounded K) (j : Bounded J) (f g : 𝓢(X,ℝ)) :
    pair (K-J) f g = pair K f g - pair J f g := by
  unfold pair
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (h.integrable _ _) (j.integrable _ _)]

theorem paired_signs (h : Bounded K) (p : ∀ f, 0 ≤ pair K f f)
    (f g : 𝓢(X,ℝ)) : |pair K f g + pair K g f| ≤ pair K f f + pair K g g := by
  have d := p (f-g)
  have a := p (f-(-g))
  rw [h.diff] at d a
  have b : pair K (-g) f = -pair K g f := by simp [pair,integral_neg]
  have c : pair K f (-g) = -pair K f g := by simp [pair,integral_neg]
  have e : pair K (-g) (-g) = pair K g g := by simp [pair]
  rw [b,c,e] at a
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [d]⟩

theorem off_diagonal (h : Bounded K) (p : ∀ f, 0 ≤ pair K f f) (x y : X) :
    |K (x,y)+K (y,x)| ≤ K (x,x)+K (y,y) :=
  le_of_tendsto_of_tendsto ((sharp h x y).add (sharp h y x)).abs
    ((sharp h x x).add (sharp h y y))
    (Eventually.of_forall fun n => paired_signs h p (probe x n) (probe y n))

theorem diagonal_bound (h : Bounded K) (p : ∀ f, 0 ≤ pair K f f)
    {D : ℝ} (e : ∀ x, K (x,x) ≤ D) (f : 𝓢(X,ℝ)) :
    pair K f f ≤ D * (∫ x, |f x|)^2 := by
  let w (z : X × X) := K z * (f z.1 * f z.2)
  have i : Integrable w := h.integrable f f
  have j : Integrable (fun z => w z.swap) (volume : Measure (X × X)) :=
    Integrable.swap (μ:=volume) (ν:=volume) i
  have q : (∫ z : X × X, w z.swap) = pair K f f := integral_prod_swap w
  have r : Integrable (fun z : X × X => 2*D*(|f z.1| * |f z.2|)) :=
    (f.integrable.abs.mul_prod f.integrable.abs).const_mul (2*D)
  have a : (∫ z, w z + w z.swap) ≤
      ∫ z : X × X, 2*D*(|f z.1| * |f z.2|) := by
    refine integral_mono (i.add j) r ?_
    intro z
    change w z + w z.swap ≤ _
    have g := (off_diagonal h p z.1 z.2).trans (add_le_add (e z.1) (e z.2))
    simp only [w,Prod.fst_swap,Prod.snd_swap,mul_comm (f z.2) (f z.1),← add_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,two_mul]
    exact mul_le_mul_of_nonneg_right g (by positivity)
  have k : (∫ z : X × X, |f z.1| * |f z.2|) = (∫ x, |f x|)*(∫ x, |f x|) :=
    integral_prod_mul (μ:=volume) (ν:=volume) (fun x => |f x|) (fun x => |f x|)
  rw [integral_add i j,q,integral_const_mul,k] at a
  change pair K f f + pair K f f ≤ _ at a
  linarith only [a]

end
end Theory.ChargeDecay
