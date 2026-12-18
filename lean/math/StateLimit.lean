import math.LaboratoryLimit

/-!
# Limits of positive functionals

Matrix expectations, nets and ultrafilter limits all give states on the
same algebra. The observables need no norm. Summable errors need only be
checked on a spanning set and give a tail bound on those tests.
-/
namespace Theory.LaboratoryLimit.State
open Filter Topology Matrix StateAutomorphisms
open scoped ComplexOrder
noncomputable section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Pull a normalized positive matrix functional back through a representation.
Faithfulness of the representation is unnecessary. -/
def ofMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ densities ι) (π : A →⋆ₐ[ℂ] Matrix ι ι ℂ) : State A where
  mean := {
    toFun a := (ρ * π a).trace
    map_add' a b := by simp [Matrix.mul_add]
    map_smul' c a := by simp
  }
  unit := by
    change (ρ * π 1).trace = 1
    rw [map_one, Matrix.mul_one, hρ.2]
  hermitian a := by
    change (ρ * π (star a)).trace = star (ρ * π a).trace
    rw [map_star, star_eq_conjTranspose, ← trace_conjTranspose, conjTranspose_mul, hρ.1.isHermitian.eq, trace_mul_comm]
  positive a := by
    change 0 ≤ (ρ * π (star a * a)).trace.re
    rw [map_mul, map_star, star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_cycle]
    exact (Complex.nonneg_iff.mp ((hρ.1.mul_mul_conjTranspose_same _).trace_nonneg)).1

section Net
variable {J : Type*} (S : J → State A) (l : Filter J)

def ConvergesAlong : Prop := ∀ a, ∃ z, Tendsto (fun i => (S i).mean a) l (𝓝 z)

variable [l.NeBot]

/-- Pointwise limits preserve normalization, linearity, adjoints and positivity. -/
def pointwiseLimit (h : ConvergesAlong S l) : State A where
  mean := {
    toFun a := (h a).choose
    map_add' a b := tendsto_nhds_unique (h (a + b)).choose_spec
      (by simpa only [map_add] using (h a).choose_spec.add (h b).choose_spec)
    map_smul' c a := tendsto_nhds_unique (h (c • a)).choose_spec
      (by simpa only [map_smul, RingHom.id_apply] using (h a).choose_spec.const_smul c)
  }
  unit := tendsto_nhds_unique (h 1).choose_spec
    (by simp only [State.unit]; exact tendsto_const_nhds)
  hermitian a := tendsto_nhds_unique (h (star a)).choose_spec
    ((h a).choose_spec.star.congr' (Eventually.of_forall fun i => ((S i).hermitian a).symm))
  positive a := ge_of_tendsto
    ((Complex.continuous_re.tendsto _).comp (h (star a * a)).choose_spec)
    (Eventually.of_forall fun i => (S i).positive a)

theorem tendsto_mean (h : ConvergesAlong S l) (a : A) :
    Tendsto (fun i => (S i).mean a) l (𝓝 ((pointwiseLimit S l h).mean a)) :=
  (h a).choose_spec

omit [l.NeBot] in
/-- It suffices to determine limits on a linear generating set. -/
theorem converges_of_span {D : Set A} (full : ∀ a, a ∈ Submodule.span ℂ D)
    (test : ∀ a ∈ D, ∃ z, Tendsto (fun i => (S i).mean a) l (𝓝 z)) :
    ConvergesAlong S l := by
  intro a
  induction full a using Submodule.span_induction with
  | mem b hb => exact test b hb
  | zero => exact ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x + y, by simpa only [map_add] using hx.add hy⟩
  | smul c a _ ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨c • x, by simpa only [map_smul] using hx.const_smul c⟩

/-- Equality in the limit is exactly vanishing discrepancy. -/
theorem equal_iff (h : ConvergesAlong S l) (a b : A) :
    (pointwiseLimit S l h).mean a = (pointwiseLimit S l h).mean b ↔
      Tendsto (fun i => (S i).mean a - (S i).mean b) l (𝓝 0) := by
  have d := (tendsto_mean S l h a).sub (tendsto_mean S l h b)
  exact ⟨fun e => by rwa [e, sub_self] at d, fun e => sub_eq_zero.mp (tendsto_nhds_unique d e)⟩
/-- To check invariance under a linear transformation, measure drift
only on generators. The transformation need not preserve the set. -/
theorem invariant_iff {D : Set A} (full : ∀ a, a ∈ Submodule.span ℂ D)
    (h : ConvergesAlong S l) (T : A →ₗ[ℂ] A) :
    (∀ a, (pointwiseLimit S l h).mean (T a) = (pointwiseLimit S l h).mean a) ↔
      ∀ a ∈ D, Tendsto (fun i => (S i).mean (T a) - (S i).mean a) l (𝓝 0) := by
  refine ⟨fun e a _ => (equal_iff S l h _ _).mp (e a), fun test a => ?_⟩
  induction full a using Submodule.span_induction with
  | mem b hb => exact (equal_iff S l h _ _).mpr (test b hb)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, hx]
end Net

section Sequence
variable (S : ℕ → State A)

/-- With no common rate across observables, summability still gives
a state and an explicit bound at every finite index. Different tests
can represent the same observable with different errors. -/
theorem summable_limit {ι : Type*} (test : ι → A)
    (full : ∀ a, a ∈ Submodule.span ℂ (Set.range test))
    (error : ι → ℕ → ℝ) (total : ∀ i, Summable (error i))
    (step : ∀ i n, dist ((S n).mean (test i)) ((S (n+1)).mean (test i)) ≤ error i n) :
    ∃ h : ConvergesAlong S atTop, ∀ i n,
      dist ((S n).mean (test i)) ((pointwiseLimit S atTop h).mean (test i)) ≤
        ∑' m, error i (n + m) := by
  have h : ConvergesAlong S atTop := by
    apply converges_of_span S atTop full
    rintro _ ⟨i, rfl⟩
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable (error i) (step i) (total i))
  exact ⟨h, fun i => dist_le_tsum_of_dist_le_of_tendsto (error i) (step i)
    (total i) (tendsto_mean S atTop h (test i))⟩
end Sequence
end
end Theory.LaboratoryLimit.State
