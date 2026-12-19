import physics.Axioms
import math.SpeedBounds

/-!
# Frame changes, time ordering and uniform speed

A simultaneous change of coordinates of a state and its dual test
preserves probabilities. A clock order gives a sign, while a bound on
distance requires separate information about the ratios.
-/
namespace Theory.Axioms
open Set
open scoped NNReal

variable {I J K : Type*}

theorem A20.transported {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : I → V ≃ₗ[ℝ] W) (x : J → V)
    (e : J → K → Module.Dual ℝ V) :
    A20 (fun i j k => ((e j k).comp (f i).symm.toLinearMap) (f i (x j))) := by
  intro i i' j k
  exact (TransportedTests.evaluation (f i) (e j k) (x j)).trans
    (TransportedTests.evaluation (f i') (e j k) (x j)).symm

theorem A20.iff_common (p : I → J → K → ℝ) :
    A20 p ↔ ∃ q : J → K → ℝ, ∀ i, p i = q := by
  constructor
  · intro h
    cases isEmpty_or_nonempty I with
    | inl hI => exact ⟨0,fun i => (hI.false i).elim⟩
    | inr hI =>
      obtain ⟨i⟩ := hI
      exact ⟨p i,fun a => funext fun j => funext fun k => h a i j k⟩
  · rintro ⟨q,h⟩ a b j k
    rw [h,h]

theorem A21.elapsed_iff (start finish : I → J → ℝ) :
    A21 (fun i j => finish i j - start i j) ↔ ∀ i j, start i j ≤ finish i j :=
  ⟨fun h i j => sub_nonneg.mp (h i j),fun h i j => sub_nonneg.mpr (h i j)⟩

theorem A22.iff_ratios (t : I → J → ℝ) (d : I → J → ℝ≥0) :
    A22 t d ↔ (∀ i j, t i j = 0 → d i j = 0) ∧
      BddAbove (range fun z : I × J => (d z.1 z.2 : ℝ) / |t z.1 z.2|) :=
  SpeedBounds.criterion t d

theorem A22.finite_iff [Finite I] [Finite J] (t : I → J → ℝ) (d : I → J → ℝ≥0) :
    A22 t d ↔ ∀ i j, t i j = 0 → d i j = 0 :=
  SpeedBounds.finite_criterion t d

/-- In the future cone of a normed space both time ordering and a
single common speed bound follow, including on its null boundary. -/
theorem future_cone {V : Type*} [SeminormedAddCommGroup V]
    (t : I → J → ℝ) (x : I → J → V) {c : ℝ} (hc : 0 < c)
    (future : ∀ i j, ‖x i j‖ ≤ c * t i j) :
    A21 t ∧ A22 t (fun i j => ‖x i j‖₊) := by
  have order : A21 t := by
    intro i j
    exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (future i j)) hc
  refine ⟨order,c,hc,fun i j => ?_⟩
  rw [abs_of_nonneg (order i j)]
  exact future i j

/-- Values between zero and one alone do not give frame invariance. -/
theorem frame_dependence :
    ∃ p : Bool → Unit → Unit → ℝ, (∀ i j k, p i j k ∈ Icc (0:ℝ) 1) ∧ ¬ A20 p := by
  refine ⟨fun i _ _ => if i then 1 else 0,?_,?_⟩
  · intro i j k
    cases i <;> simp
  · intro h
    exact one_ne_zero (h true false () ())

theorem bounded_backwards :
    A22 (fun _ _ : Unit => -1) (fun _ _ => 1) ∧ ¬ A21 (fun _ _ : Unit => -1) := by
  refine ⟨⟨1,one_pos,fun _ _ => by norm_num⟩,fun h => ?_⟩
  have := h () ()
  norm_num at this

theorem positive_unbounded :
    A21 (fun (_ : Unit) (_ : ℕ) => 1) ∧
      ¬ A22 (fun (_ : Unit) (_ : ℕ) => 1) (fun _ n => n) := by
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  rintro ⟨c,hc,h⟩
  exact SpeedBounds.unbounded ⟨c,hc,fun n => by simpa using h () n⟩

end Theory.Axioms
