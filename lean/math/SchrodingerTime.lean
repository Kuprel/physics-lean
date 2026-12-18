import math.SchrodingerVectors
import math.DysonFlow

/-!
# Two-parameter Schrödinger evolution

The times in a unitary cocycle need not be interchangeable. Only the
diagonal derivatives are specified, with continuous dependence on their
base point. They recover a unique continuous self-adjoint family. The
Dyson series supplies the converse and solves every initial value problem.
-/

namespace Theory.SchrodingerMath
noncomputable section
open Complex
open scoped InnerProductSpace

section Algebra
variable {A : Type*} [CStarAlgebra A]

/-- `V a t` takes data at `a` to data at `t`. Only the second argument
is differentiated, initially only at the diagonal. -/
structure Cocycle (V : ℝ → ℝ → A) : Prop where
  unitary : ∀ a t, V a t ∈ unitary A
  compose : ∀ a b t, V b t * V a b = V a t
  diagonal : ∀ a, DifferentiableAt ℝ (V a) a
  regular : Continuous (fun a => deriv (V a) a)

/-- A first-order differential equation with arbitrary initial time. -/
def Evolves (H : ℝ → A) (V : ℝ → ℝ → A) : Prop :=
  (∀ a, V a a = 1) ∧ ∀ a t, HasDerivAt (V a) (-I • (H t * V a t)) t

variable {V : ℝ → ℝ → A} {H : ℝ → A}

theorem Cocycle.initial (h : Cocycle V) (a : ℝ) : V a a = 1 := by
  have e := (Unitary.mem_iff.mp (h.unitary a a)).1
  calc
    V a a = star (V a a) * V a a * V a a := by rw [e,one_mul]
    _ = 1 := by rw [mul_assoc,h.compose,e]

/-- Composition propagates an infinitesimal rate to every starting time. -/
theorem Cocycle.rate (h : Cocycle V) (a t : ℝ) :
    HasDerivAt (V a) (deriv (V t) t * V a t) t := by
  have d := (h.diagonal t).hasDerivAt.mul_const (V a t)
  simpa only [h.compose] using d

theorem Cocycle.skew (h : Cocycle V) (t : ℝ) :
    star (deriv (V t) t) = -deriv (V t) t := by
  have d := (h.diagonal t).hasDerivAt
  have e : (fun s => star (V t s)) * V t = fun _ => (1 : A) :=
    funext fun s => (Unitary.mem_iff.mp (h.unitary t s)).1
  have p := d.star.mul d
  rw [e,h.initial,star_one,one_mul,mul_one] at p
  exact eq_neg_of_add_eq_zero_left (p.unique (hasDerivAt_const t 1))

theorem Evolves.diagonal (h : Evolves H V) (a : ℝ) :
    I • deriv (V a) a = H a := by
  rw [(h.2 a a).deriv,h.1,mul_one,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]

/-- In particular this recovers the instantaneous operator, even when
operators at different times do not commute. -/
theorem Cocycle.generator (h : Cocycle V) :
    ∃! H : ℝ → A, Continuous H ∧ (∀ t, IsSelfAdjoint (H t)) ∧ Evolves H V := by
  let H (t : ℝ) := I • deriv (V t) t
  refine ⟨H,⟨continuous_const.smul h.regular,?_,h.initial,?_⟩,?_⟩
  · intro t
    change star (I • deriv (V t) t) = _
    simp [h.skew,H]
  · intro a t
    unfold H
    rw [smul_mul_assoc,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
    exact h.rate a t
  · intro K hk
    exact funext fun t => (hk.2.2.diagonal t).symm

variable [Nontrivial A]

/-- The ordered series is the only two-parameter solution. -/
theorem ordered_series (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) :
    Evolves H V ↔ V = Dyson.U (Dyson.generator H) := by
  have p := Dyson.propagator hc hh
  constructor
  · intro hv
    have skew (t : ℝ) : star (Dyson.generator H t) = -Dyson.generator H t := by
      simp [Dyson.generator,(hh t).star_eq]
    funext a
    exact Dyson.unique (X := V a) (Y := Dyson.U (Dyson.generator H) a) skew
      (fun t => by rw [Dyson.generator,smul_mul_assoc]; exact hv.2 a t)
      (Dyson.rate a (show Continuous (Dyson.generator H) from continuous_const.smul hc))
      (a := a) ((hv.1 a).trans (p.2.1 a).symm)
  · rintro rfl
    exact ⟨p.2.1,fun a t => (p.2.2.1 a t).2⟩

theorem ordered_cocycle (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) :
    Cocycle (Dyson.U (Dyson.generator H)) := by
  have p := Dyson.propagator hc hh
  refine ⟨fun a t => (p.2.2.1 a t).1,p.2.2.2.1,fun a => (p.2.2.1 a a).2.differentiableAt,?_⟩
  have e : (fun a => deriv (Dyson.U (Dyson.generator H) a) a) = fun a => -I • H a := by
    funext a
    rw [(p.2.2.1 a a).2.deriv,p.2.1,mul_one]
  rw [e]
  exact continuous_const.smul hc

/-- The two-sided classification for bounded, time-dependent generators. -/
theorem time_dependent (V : ℝ → ℝ → A) :
    Cocycle V ↔ ∃! H : ℝ → A,
      Continuous H ∧ (∀ t, IsSelfAdjoint (H t)) ∧ Evolves H V := by
  refine ⟨Cocycle.generator,?_⟩
  rintro ⟨H,⟨hc,hh,h⟩,_⟩
  rw [(ordered_series hc hh).mp h]
  exact ordered_cocycle hc hh

end Algebra

section Vectors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

theorem symmetric_of_star {B : Op} (h : IsSelfAdjoint B) : B.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ
  have e := ContinuousLinearMap.adjoint_inner_left B y x
  rwa [← ContinuousLinearMap.star_eq_adjoint,h.star_eq] at e

/-- Every vector trajectory has the prescribed instantaneous rate. -/
theorem Evolves.vector {H : ℝ → Op} {V : ℝ → ℝ → Op} (h : Evolves H V) (a : ℝ)
    (x : E) (t : ℝ) : HasDerivAt (fun s => V a s x) (-I • H t (V a t x)) t := by
  let L := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt t (h.2 a t)

/-- There is a unique solution for every starting time and vector. Its
norm is constant, even when no fixed operator diagonalizes the family. -/
theorem time_dependent_initial_value {H : ℝ → Op} (hc : Continuous H)
    (hh : ∀ t, IsSelfAdjoint (H t)) (a : ℝ) (x : E) :
    ∃! ψ : ℝ → E, ψ a = x ∧ ∀ t, HasDerivAt ψ (-I • H t (ψ t)) t := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    exact ⟨fun _ => x,⟨rfl,fun t =>
      (hasDerivAt_const t x).congr_deriv (Subsingleton.elim _ _)⟩,fun _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    let V := Dyson.U (Dyson.generator H)
    have hv : Evolves H V := (ordered_series hc hh).mpr rfl
    let ψ := fun t => V a t x
    have hz : ψ a = x := by simp [ψ,hv.1]
    have d (t : ℝ) : HasDerivAt ψ (-I • H t (ψ t)) t := hv.vector a x t
    refine ⟨ψ,⟨hz,d⟩,?_⟩
    rintro φ ⟨hf,df⟩
    have dk (s : ℝ) : HasDerivAt (φ - ψ) (-I • H s ((φ - ψ) s)) s := by
      rw [Pi.sub_apply,map_sub,smul_sub]
      exact (df s).sub (d s)
    funext t
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have f := overlap dk dk (fun s => symmetric_of_star (hh s) _ _) t a
    simpa only [Pi.sub_apply,hf,hz,sub_self,inner_zero_right] using f

end Vectors
end
end Theory.SchrodingerMath
