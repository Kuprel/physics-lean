import FromAxioms.Forces

/-!
# Sourced gravitational waves in harmonic gauge

Use commuting partial derivatives on a real vector space of fields. This
includes complex spatial Fourier amplitudes with continuous time. The
signature is (−,+,+,+), so □ is minus the second time derivative plus
the spatial Laplacian. The normalization of the source is G = κ T.
-/

namespace FromAxioms.HarmonicGauge
noncomputable section

open Forces (sgn eta)

abbrev Index := Fin 4
abbrev Tensor (V : Type) := Index → Index → V
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def trace (h : Tensor V) := ∑ i, sgn i • h i i
def reverse (h : Tensor V) : Tensor V := fun i j => h i j - (eta i j / 2) • trace h

theorem reverse_trace (h : Tensor V) : trace (reverse h) = -trace h := by
  simp only [trace, reverse, Fin.sum_univ_four, Forces.eta_00, Forces.eta_11, Forces.eta_22,
    Forces.eta_33, Forces.sgn_0, Forces.sgn_1, Forces.sgn_2, Forces.sgn_3]
  module

theorem involution (h : Tensor V) : reverse (reverse h) = h := by
  funext i j
  simp [reverse, reverse_trace]

variable (D : Index → Module.End ℝ V)
def Commutes := ∀ i j f, D i (D j f) = D j (D i f)
def box : Module.End ℝ V := ∑ i, sgn i • ((D i).comp (D i))
def div (h : Tensor V) (j : Index) := ∑ i, sgn i • D i (h i j)
def constraint (h : Tensor V) := div D (reverse h)

theorem wave (f : V) : box D f = ∑ i, sgn i • D i (D i f) := by
  simp [box, LinearMap.sum_apply]

theorem expand (h : Tensor V) (j : Index) :
    constraint D h j = div D h j - (1/2 : ℝ) • D j (trace h) := by
  simp only [constraint, div, reverse, map_sub, map_smul, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [eta, if_pos rfl, smul_smul]
    fin_cases j <;> norm_num [sgn]
  · intro i _ hij
    simp [eta, hij]
  · simp

/-- The first variation at the flat metric with all four indices down.
The substitution ∂ᵢ ↦ i kᵢ gives `Forces.riemann`. -/
def curvature (h : Tensor V) (i j l m : Index) : V :=
  (1/2 : ℝ) • (D j (D l (h i m)) + D i (D m (h j l)) -
    D i (D l (h j m)) - D j (D m (h i l)))

def ricci (h : Tensor V) : Tensor V := fun j m => ∑ i, sgn i • curvature D h i j i m
def einstein (h : Tensor V) := reverse (ricci D h)

theorem ricci_identity (hc : Commutes D) (h : Tensor V) (hs : ∀ i j, h i j = h j i)
    (j m : Index) :
    ricci D h j m = (1/2 : ℝ) •
      (D j (constraint D h m) + D m (constraint D h j) - box D (h j m)) := by
  simp only [expand, div, trace, wave, map_sub, map_sum, map_smul, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ricci, curvature]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs j i, hc i m, hc m j (h i i)]
  module

theorem reduction (hc : Commutes D) (h : Tensor V) (hs : ∀ i j, h i j = h j i)
    (hg : constraint D h = 0) (j m : Index) :
    einstein D h j m = (-1/2 : ℝ) • box D (reverse h j m) := by
  have r (a b : Index) : ricci D h a b = (-1/2 : ℝ) • box D (h a b) := by
    rw [ricci_identity D hc h hs, hg]
    simp only [Pi.zero_apply, map_zero]
    module
  simp only [einstein, reverse, trace, r, map_sub, map_sum, map_smul]
  rw [show (∑ i, sgn i • ((-1/2 : ℝ) • box D (h i i))) =
      (-1/2 : ℝ) • ∑ i, sgn i • box D (h i i) by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)]
  module

def Reduced (h T : Tensor V) (κ : ℝ) : Prop :=
  ∀ i j, box D (reverse h i j) = (-2 * κ) • T i j

/-- In harmonic gauge the Einstein equation is a sourced wave equation
for the trace-reversed metric perturbation. -/
theorem sourced (hc : Commutes D) (h T : Tensor V) (hs : ∀ i j, h i j = h j i)
    (hg : constraint D h = 0) (κ : ℝ) :
    einstein D h = κ • T ↔ Reduced D h T κ := by
  constructor
  · intro he i j
    have e := congrFun (congrFun he i) j
    rw [reduction D hc h hs hg] at e
    simp only [Pi.smul_apply] at e
    rw [mul_smul, ← e, smul_smul]
    norm_num
  · intro hw
    funext i j
    rw [reduction D hc h hs hg, hw i j]
    simp only [Pi.smul_apply]
    module

theorem box_commutes (hc : Commutes D) (i : Index) (f : V) :
    box D (D i f) = D i (box D f) := by
  simp only [wave, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc j i f, hc j i]

/-- No gauge assumption on the solution of the reduced system is needed
to derive the wave equation for its constraint. -/
theorem constraint_wave (hc : Commutes D) {h T : Tensor V} {κ : ℝ}
    (hw : Reduced D h T κ) (ht : div D T = 0) (j : Index) :
    box D (constraint D h j) = 0 := by
  calc
    _ = (-2 * κ) • div D T j := by
      simp only [constraint, div, map_sum, map_smul, box_commutes D hc, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hw i j, map_smul, smul_comm]
    _ = 0 := by rw [ht, Pi.zero_apply, smul_zero]

end
end FromAxioms.HarmonicGauge
