import Mathlib
import math.Irreducible

/-!
# The space of observed events

A table has two event roles, preparation and comparison. The diagonal
uses both roles at the same event. Normalizing the four entries for a
pair removes independent row and column multipliers. The data supply a
topology and a class of smooth parametrizations on an arbitrary type.
-/

namespace Theory.EventGeometry
noncomputable section
open Set Filter Topology
open scoped Real ContDiff

abbrev Table (E : Type*) := E → E → ℝ

variable {E F : Type*} (P D : Table E)

def Valid := ∀ x y, P x y ∈ Ioc (0 : ℝ) 1

/-- The signed contrast. The factor π is the choice of Gaussian units. -/
def contrast (x y : E) : ℝ :=
  (Real.log (P x x) + Real.log (P y y) - Real.log (P x y) - Real.log (P y x)) / (2*π)

@[simp] theorem contrast_self (x : E) : contrast P x x = 0 := by
  unfold contrast
  ring

theorem contrast_symm (x y : E) : contrast P x y = contrast P y x := by
  unfold contrast
  ring

theorem contrast_relabel (f : F → E) (x y : F) :
    contrast (fun u v => P (f u) (f v)) x y = contrast P (f x) (f y) := rfl

theorem ratio (h : Valid P) (x y : E) :
    contrast P x y = Real.log (P x x * P y y / (P x y * P y x)) / (2*π) := by
  have n (i j : E) := (h i j).1.ne'
  rw [contrast,Real.log_div (mul_ne_zero (n _ _) (n _ _)) (mul_ne_zero (n _ _) (n _ _)),
    Real.log_mul (n _ _) (n _ _),Real.log_mul (n _ _) (n _ _)]
  ring

theorem scale_invariant (h : Valid P) (a b : E → ℝ) (ha : ∀ x, 0 < a x)
    (hb : ∀ x, 0 < b x) :
    contrast (fun x y => a x * P x y * b y) = contrast P := by
  have l (x y : E) : Real.log (a x * P x y * b y) =
      Real.log (a x) + Real.log (P x y) + Real.log (b y) := by
    rw [Real.log_mul (mul_ne_zero (ha x).ne' (h x y).1.ne') (hb y).ne',
      Real.log_mul (ha x).ne' (h x y).1.ne']
  funext x y
  simp only [contrast,l]
  ring

/-- For a single self-compared family, the sign needed for a timelike
direction is impossible. -/
theorem self_nonnegative (h : Valid P) (diag : ∀ x, P x x = 1) (x y : E) :
    0 ≤ contrast P x y := by
  rw [contrast,diag,diag,Real.log_one]
  apply div_nonneg _ (by positivity)
  linarith [Real.log_nonpos (h x y).1.le (h x y).2,
    Real.log_nonpos (h y x).1.le (h y x).2]

/-- Operationally distinguishable events are the different profiles. -/
abbrev Observed := range D

def observe (x : E) : Observed D := rangeFactorization D x

theorem observe_onto : Function.Surjective (observe D) := rangeFactorization_surjective

theorem observe_eq {x y : E} :
    observe D x = observe D y ↔ ∀ a, D x a = D y a := by
  rw [Subtype.ext_iff]
  exact funext_iff

/-- The coarsest topology making all single-landmark readings continuous. -/
abbrev topology : TopologicalSpace E := TopologicalSpace.induced D inferInstance

def near (x : E) := @nhds E (topology D) x

theorem near_iff {A : Type*} {l : Filter A} {c : A → E} {x : E} :
    Tendsto c l (near D x) ↔ ∀ a, Tendsto (fun t => D (c t) a) l (𝓝 (D x a)) := by
  rw [near,topology,nhds_induced,tendsto_comap_iff,tendsto_pi_nhds]
  rfl

theorem near_same {x y : E} (h : D x = D y) : near D x = near D y := by
  unfold near topology
  rw [nhds_induced,nhds_induced,h]

theorem near_relabel (e : F ≃ E) (x : F) :
    near (fun u v => D (e u) (e v)) x = comap e (near D (e x)) := by
  apply le_antisymm
  · apply tendsto_id'.mp
    rw [tendsto_comap_iff,Function.comp_id,near_iff]
    intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    exact (near_iff (fun u v => D (e u) (e v))).mp tendsto_id b
  · apply tendsto_id'.mp
    rw [near_iff]
    exact fun a => (near_iff D).mp tendsto_comap (e a)

theorem hausdorff_iff : @T2Space E (topology D) ↔ Function.Injective D := by
  let _ := topology D
  constructor
  · intro t x y eq
    exact nhds_injective (show 𝓝 x = 𝓝 y from near_same D eq)
  · exact fun h => (IsEmbedding.induced h).t2Space

/-- If reports depend only on an existing clock, independent event
labels with equal clock readings cannot be separated by those reports. -/
theorem factors_through {X : Type*} (f : E → X) (g : X → E → ℝ)
    (h : ∀ x y, D x y = g (f x) y) {x y : E} (same : f x = f y) :
    observe D x = observe D y ∧ near D x = near D y := by
  have e : D x = D y := funext fun a => by rw [h,h,same]
  exact ⟨(observe_eq D).mpr (congrFun e),near_same D e⟩

/-- Smoothness is tested against every event profile. No topological or
differentiable structure on E is an argument. -/
def Plot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : V → E) (x : V) : Prop :=
  ∀ a, ContDiffAt ℝ ∞ (fun z => D (c z) a) x

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {D} {c : V → E} {x : V}

theorem Plot.tendsto (h : Plot D c x) : Tendsto c (𝓝 x) (near D (c x)) :=
  (near_iff D).mpr fun a => (h a).continuousAt

theorem Plot.comp {f : W → V} {y : W} (h : Plot D c (f y))
    (hf : ContDiffAt ℝ ∞ f y) : Plot D (c ∘ f) y :=
  fun a => (h a).comp y hf

theorem plot_relabel (e : F ≃ E) (f : V → F) (x : V) :
    Plot (fun u v => D (e u) (e v)) f x ↔ Plot D (e ∘ f) x := by
  constructor
  · intro h a
    obtain ⟨b,rfl⟩ := e.surjective a
    exact h b
  · exact fun h a => h (e a)

end
end Theory.EventGeometry
