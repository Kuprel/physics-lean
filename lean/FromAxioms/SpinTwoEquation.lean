import FromAxioms.SpinTwoWaves

/-!
# Weak field equation from the normalized action

Vary the metric at fixed connection, and independently impose stationarity
in the connection. Use the inverse metric matter convention −δg⁻¹ : T / 2.
The source coefficient in the weak Einstein equation is a conclusion.
-/
namespace FromAxioms.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse

def matter (h T : Field) := -(1/2 : ℝ) * pair (inverseChange h) (of T)

theorem matter_eq (h T : Field) : matter h T = Reciprocity.pair h T / 2 := by
  simp only [matter, pair, inverseChange, of_apply, neg_mul, Finset.sum_neg_distrib,
    Reciprocity.pair]
  ring

def coupled (κ : ℝ) (k : Vec) (T h : Field) (C : Connection) (x : Vec) :=
  physical κ k h C x + matter h T

theorem pair_line (h u T : Field) (t : ℝ) :
    Reciprocity.pair (h+t • u) T = Reciprocity.pair h T + t * Reciprocity.pair u T := by
  simp only [Reciprocity.pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem metric_line (k : Vec) (h u : Field) (C : Connection) (t : ℝ) :
    action k (h + t • u) C = action k h C + t * mixed k u C := by
  simp only [action, mixed, coupling, pair_line]
  ring

variable {k : Vec} {κ : ℝ} {h T : Field} {C : Connection}

def residual (κ : ℝ) (k : Vec) (T h : Field) :=
  candidate 1 (-1) 1 (-1) 1 k h - (2*κ) • T

theorem pair_residual (κ : ℝ) (k : Vec) (T h u : Field) :
    Reciprocity.pair u (residual κ k T h) =
      Reciprocity.pair u (candidate 1 (-1) 1 (-1) 1 k h) - 2*κ * Reciprocity.pair u T := by
  simp only [Reciprocity.pair, residual, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem first (hκ : κ ≠ 0) (hh : Sym h) (hc : Stationary k h C) (T : Field)
    (x : Vec) {u : Field} (hu : Sym u) :
    HasDerivAt (fun t : ℝ => coupled κ k T (h+t • u) C x)
      (-(4*κ)⁻¹ * Reciprocity.pair u (residual κ k T h)) 0 := by
  have he (t : ℝ) : coupled κ k T (h+t • u) C x =
      coupled κ k T h C x + t * (-(4*κ)⁻¹ * Reciprocity.pair u (residual κ k T h)) := by
    simp only [coupled, physical_eq, metric_line, matter_eq, pair_line,
      hc.response_eq hh hu, pair_residual, SpinTwoSource.scale]
    field_simp
    ring
  rw [funext he]
  simpa using! (((hasDerivAt_id' (0 : ℝ)).mul_const
    (-(4*κ)⁻¹ * Reciprocity.pair u (residual κ k T h))).const_add (coupled κ k T h C x))

/-- The independent metric and connection tests on the physical action. -/
def Extremum (κ : ℝ) (k : Vec) (T h : Field) (C : Connection) (x : Vec) : Prop :=
  (TorsionFree C ∧ ∀ P : Connection, TorsionFree P →
    HasDerivAt (fun t : ℝ => physical κ k h (C + t • P) x) 0 0) ∧
  ∀ u : Field, Sym u → HasDerivAt (fun t : ℝ => coupled κ k T (h+t • u) C x) 0 0

theorem equation (hκ : κ ≠ 0) (hh : Sym h) (hT : Sym T) (x : Vec) :
    Extremum κ k T h C x ↔
      Stationary k h C ∧ candidate 1 (-1) 1 (-1) 1 k h = (2*κ) • T := by
  rw [Extremum, stationary_iff hκ]
  refine and_congr_right fun hc => ?_
  constructor
  · intro he
    have symm : Sym (residual κ k T h) := by
      intro i j
      simp only [residual, Pi.sub_apply, Pi.smul_apply, hT i j,
        Reciprocity.candidate_symm _ _ _ _ _ _ hh i j]
    have hz (u : Field) (hu : Sym u) : Reciprocity.pair u (residual κ k T h) = 0 := by
      have hn : -(4*κ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) hκ))
      exact (mul_eq_zero.mp ((first hκ hh hc T x hu).unique (he u hu))).resolve_left hn
    apply sub_eq_zero.mp
    exact funext fun i => funext fun j => Reciprocity.eq_zero_of_pair symm hz i j
  · intro he u hu
    have hz : residual κ k T h = 0 := sub_eq_zero.mpr he
    simpa only [hz, show Reciprocity.pair u 0 = 0 by simp [Reciprocity.pair], mul_zero]
      using first hκ hh hc T x hu

/-- Eliminating the connection requires no matching condition on the source. -/
theorem eliminate (hκ : κ ≠ 0) (hh : Sym h) (hT : Sym T) (x : Vec) :
    (∃ C, Extremum κ k T h C x) ↔ candidate 1 (-1) 1 (-1) 1 k h = (2*κ) • T := by
  simp only [equation hκ hh hT]
  exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨_, stationary k hh, he⟩⟩

end
end FromAxioms.SpinTwoMode
