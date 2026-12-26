import math.HaarChain
import math.FaceCumulant

/-!
# Exact connected correlators on an oriented surface

The k+1 normalized real traces use k shared edges and a product of
h commutators. The entire edge set has the product Haar probability.
Joint cumulants in this family are nonzero in every arity and genus.
-/
namespace Theory.HaarGraph
noncomputable section
set_option autoImplicit false
open MeasureTheory Matrix Wilson Finset
open scoped Classical

variable {G n : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [SecondCountableTopology G]
  [Fintype n] [DecidableEq n] [Nonempty n] {k h : ℕ}
  [Group G] [IsTopologicalGroup G]

abbrev Pairs (G : Type*) (h : ℕ) := Fin h → G × G

def surface : (h : ℕ) → Pairs G h → G
  | 0,_ => 1
  | h+1,u => handle (u 0).2 (u 0).1 * surface h (fun i => u i.succ)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem surface_cont (h : ℕ) : Continuous (surface (G := G) h) := by
  induction h with
  | zero => exact continuous_const
  | succ h e =>
    rw [show surface (G := G) (h+1) = fun u =>
      handle (u 0).2 (u 0).1 * surface h (fun i => u i.succ) from rfl]
    unfold handle
    fun_prop

variable (R : Colour G n) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem handles (h : ℕ) (x : G) :
    (∫ u, R.χ (x * surface h u) ∂links (ν.prod ν) h) =
      R.χ x / (Fintype.card n : ℝ)^(2*h) := by
  induction h generalizing x with
  | zero => simp [surface]
  | succ h e =>
    have a : Continuous (fun u : Pairs G (h+1) => R.χ (x * surface (h+1) u)) :=
      R.χ.continuous.comp (continuous_const.mul (surface_cont _))
    rw [first _ a]
    simp only [surface,Fin.cons_zero,Fin.cons_succ,← mul_assoc,e,integral_div]
    have b : Continuous (fun w : G × G => R.χ (x * handle w.2 w.1)) := by
      unfold handle
      fun_prop
    rw [integral_prod _ (finite (ν.prod ν) b),handle_character,
      Nat.mul_succ,pow_add,pow_two]
    ring

def momentSet (h k : ℕ) (b : Finset (Fin (k+1))) :=
  ∫ w : Pairs G h × (Fin k → G), product R k (fun i => i ∈ b) 1 (surface h w.1) w.2
    ∂((links (ν.prod ν) h).prod (links ν k))

def connected (h k : ℕ) : ℝ := joint (momentSet R ν h k)

variable [ν.IsMulRightInvariant] [ν.IsInvInvariant]

theorem integrate (h k : ℕ) (b : Finset (Fin (k+1))) :
    momentSet R ν h k b =
      ∫ u, (if ∀ i, i ∈ b then R.coeff ν ^ k * R.χ (1 * surface h u)
        else if ∀ i, i ∉ b then 1 else 0) ∂links (ν.prod ν) h := by
  let f (w : Pairs G h × (Fin k → G)) :=
    product R k (fun i => i ∈ b) 1 (surface h w.1) w.2
  have c : Continuous f :=
    continuous_product R continuous_const ((surface_cont h).comp continuous_fst)
      continuous_snd (fun i => i ∈ b)
  rw [momentSet,integral_prod f (finite _ c)]
  apply integral_congr_ae
  filter_upwards with u
  have g := chain R ν k (fun i => i ∈ b) 1 (surface h u)
  by_cases a : ∀ i, i ∈ b <;> by_cases d : ∀ i, i ∉ b <;>
    simpa only [moment,f,a,d,ite_true,ite_false] using g

theorem vanish (h k : ℕ) (b : Finset (Fin (k+1))) (e : b.Nonempty) (d : b ≠ univ) :
    momentSet R ν h k b = 0 := by
  have v : ¬∀ i, i ∈ b := fun a => d (Finset.eq_univ_of_forall a)
  obtain ⟨i,q⟩ := e
  have w : ¬∀ i, i ∉ b := fun a => a i q
  rw [integrate]
  simp only [ite_eq_right v,ite_eq_right w,integral_zero]

theorem all_faces (h k : ℕ) :
    connected R ν h k = R.coeff ν ^ k / (Fintype.card n : ℝ)^(2*h) := by
  rw [connected,minimal _ (vanish R ν h k),integrate]
  simp only [mem_univ,implies_true,ite_true,integral_const_mul,handles,Colour.χ_one,mul_one_div]

end
end Theory.HaarGraph
