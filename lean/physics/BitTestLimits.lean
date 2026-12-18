import math.BitTestLimits
import physics.OperationalConsequences

open Theory.OperationalProperties

namespace Theory.BitTestLimits
noncomputable section
open Set ModelOperations Axioms Filter Topology

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    (O : Operations W)

/-- An affine rule on the reduced coordinates is realized by a single
available test in the original laboratory, including its constant term. -/
theorem affine (a6 : BitCompleteness O) (closed : ClosedTests O) (C : W →ₗ[ℝ] ℝ × V)
    (S : Set V) (cal : C '' O.states = (fun v => ((1:ℝ),v)) '' S)
    (e : V →ᵃ[ℝ] ℝ) (valid : MapsTo e S (Icc 0 1)) :
    homogenize C e ∈ O.effects ∧ ∀ v ∈ S,
      ∃ x ∈ O.states, C x = (1,v) ∧ homogenize C e x = e v := by
  constructor
  · apply (exact_iff O a6.approx).mp closed
    intro x hx
    obtain ⟨v,hv,he⟩ := cal.subset (mem_image_of_mem C hx)
    rw [evaluate C e he.symm]
    exact valid hv
  · intro v hv
    obtain ⟨x,hx,he⟩ := cal.symm.subset (mem_image_of_mem _ hv)
    exact ⟨x,hx,he,evaluate C e he⟩

theorem completeness_iff : BitCompleteness O ↔ Approximation O ∧
    ∀ e : Module.Dual ℝ W, MapsTo e O.states (Icc 0 1) →
      ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 0 → e y = 1 →
        ∃ g ∈ O.effects, g x = 0 ∧ g y = 1 :=
  ⟨fun h => ⟨h.approx,fun _ he _ hx _ hy => h.distinguish he hx hy⟩,
   fun h => ⟨h.1,attainment O h.2⟩⟩

theorem of_all_effects (full : ∀ e : Module.Dual ℝ W,
    MapsTo e O.states (Icc 0 1) → e ∈ O.effects) : BitCompleteness O :=
  ⟨fun e he _ h => ⟨e,full e he,fun _ _ => by simpa⟩,
    attainment O (fun e he _ _ _ _ h0 h1 => ⟨e,full e he,h0,h1⟩)⟩

section Missing
variable (K : Set W) (x : W)

theorem still_dense (hx : x ∈ K) : BitCompleteness (punctured K) := by
  refine ⟨?_,attainment _ (fun e he y hy _ _ h0 h1 =>
    ⟨e,⟨he,y,hy,by rw [h0]; norm_num⟩,h0,h1⟩)⟩
  intro e valid ε hε
  by_cases h : e x = 1/2
  · let d := min (ε/2) (1/2)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have small : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have bd : d ≤ 1/2 := min_le_right _ _
    have pos : 0 ≤ 1-d := by linarith
    refine ⟨(1-d) • e,⟨?_,x,hx,?_⟩,?_⟩
    · intro y hy
      obtain ⟨lo,hi⟩ := valid hy
      change (1-d) * e y ∈ Icc (0:ℝ) 1
      exact ⟨mul_nonneg pos lo,(mul_le_of_le_one_right pos hi).trans (by linarith)⟩
    · change (1-d) * e x ≠ 1/2
      rw [h]
      linarith
    · intro y hy
      obtain ⟨lo,hi⟩ := valid hy
      change |(1-d) * e y - e y| < ε
      rw [show (1-d) * e y - e y = -(d * e y) by ring,abs_neg,
        abs_of_nonneg (mul_nonneg hd.le lo)]
      exact (mul_le_of_le_one_right hd.le hi).trans_lt small
  · exact ⟨e,⟨valid,x,hx,h⟩,fun _ _ => by simpa⟩

theorem missing_half (hx : x ∈ K) (unit : Module.Dual ℝ W) (hu : ∀ y ∈ K, unit y = 1) :
    BitCompleteness (punctured K) ∧ ¬ ClosedTests (punctured K) := by
  refine ⟨still_dense K x hx,fun hc => ?_⟩
  have hv : MapsTo (⇑((1/2:ℝ) • unit)) K (Icc 0 1) := by
    intro y hy
    simp only [LinearMap.smul_apply,smul_eq_mul,hu y hy,mem_Icc]
    norm_num
  obtain ⟨y,hy,bad⟩ := ((exact_iff _ (still_dense K x hx).approx).mp hc _ hv).2
  exact bad (by simp [hu y hy])
end Missing
end
end Theory.BitTestLimits
