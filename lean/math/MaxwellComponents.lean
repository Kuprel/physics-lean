import math.CausalMaxwell
import math.Poynting

/-!
# All four Maxwell laws in space and time

Resolve the antisymmetric field in the (+,−,−,−) frame. The spatial
current has its index raised. Use rationalized units with light speed,
permittivity and permeability equal to one. The same six components
give the energy and flux in the Poynting identity.
-/

namespace Theory.Electrodynamics
noncomputable section
open Retarded Poynting MaxwellPotential
open scoped ContDiff

def electric (F : TwoField) : Field := fun i => F T (axis i)
def magnetic (F : TwoField) : Field := fun i => F (axis (i+2)) (axis (i+1))
def charge (J : Covector) := component J T
def current (J : Covector) : Field := fun i => -component J (axis i)

def div (V : Field) : Scalar := ∑ i, dir (axis i) (V i)

theorem div_at (V : Field) (x) : div V x = ∑ i, dir (axis i) (V i) x := by
  simp [div,Finset.sum_apply]

theorem x_axis : axis 0 = X := by
  ext i <;> first | (fin_cases i <;> simp [axis,X]) | rfl
theorem y_axis : axis 1 = Y := by
  ext i <;> first | (fin_cases i <;> simp [axis,Y]) | rfl
theorem z_axis : axis 2 = Z := by
  ext i <;> first | (fin_cases i <;> simp [axis,Z]) | rfl

theorem cycle (V : Field) (i : Fin 3) :
    (∑ j, V j) = V i + V (i+1) + V (i+2) := by
  have k : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases k with rfl|rfl|rfl
  · rw [Fin.sum_univ_three]; rfl
  · rw [Fin.sum_univ_three]
    change V 0 + V 1 + V 2 = V 1 + V 2 + V 0
    abel
  · rw [Fin.sum_univ_three]
    change V 0 + V 1 + V 2 = V 2 + V 0 + V 1
    abel

theorem spatial_trace (V : Event → Scalar) :
    traceM V = V T - ∑ i, V (axis i) := by
  rw [traceM,Fin.sum_univ_three,x_axis,y_axis,z_axis]
  abel

theorem split_divergence (J : Covector) :
    divergence J = dir T (charge J) + div (current J) := by
  rw [divergence,spatial_trace]
  simp only [div,current,dir_opp,charge,Finset.sum_neg_distrib,sub_eq_add_neg]

variable {F : TwoField} {J : Covector}

theorem continuity (h : FieldLaws F J) : dir T (charge J) + div (current J) = 0 := by
  rw [← split_divergence,h.conserved]

theorem gauss (h : FieldLaws F J) : div (electric F) = charge J := by
  rw [charge,← h.source T,spatial_trace,h.diagonal,dir_null]
  have e (i) : F (axis i) T = -electric F i := h.skew _ _
  simp only [e,dir_opp,Finset.sum_neg_distrib,div,zero_sub,neg_neg]

theorem gauss_magnetic (h : FieldLaws F J) : div (magnetic F) = 0 := by
  rw [div, Fin.sum_univ_three]
  change dir (axis 0) (F (axis 2) (axis 1)) +
         dir (axis 1) (F (axis 0) (axis 2)) +
         dir (axis 2) (F (axis 1) (axis 0)) = 0
  rw [add_right_comm]
  exact h.closed _ _ _

theorem faraday (h : FieldLaws F J) (x : Event) (i : Fin 3) :
    dir T (magnetic F i) x = -rot (electric F) i x := by
  rw [magnetic, h.cyclic T,Pi.sub_apply,rot,neg_sub]
  rfl

theorem ampere (h : FieldLaws F J) (x : Event) (i : Fin 3) :
    dir T (electric F i) x = rot (magnetic F) i x - current J i x := by
  have b : magnetic F (i+2) = F (axis (i+1)) (axis i) := by
    fin_cases i <;> rfl
  have c : magnetic F (i+1) = F (axis i) (axis (i+2)) := by
    fin_cases i <;> rfl
  have e := h.source (axis i)
  rw [spatial_trace,cycle _ i,h.diagonal,dir_null,h.skew (axis (i+2)),dir_opp,
    ← b,← c] at e
  have d := congrFun e x
  simp only [Pi.sub_apply,Pi.add_apply,Pi.zero_apply,Pi.neg_apply] at d
  simp only [electric,rot,current,Pi.neg_apply]
  linarith

/-- Gauss's two constraints together with both evolution equations. -/
structure MaxwellLaws (E B j : Field) (ρ : Scalar) : Prop extends Equations 1 1 E B j where
  electric_flux : div E = ρ
  magnetic_flux : div B = 0

theorem all_four (h : FieldLaws F J) (hj : ContDiff ℝ ∞ J) :
    MaxwellLaws (electric F) (magnetic F) (current J) (charge J) where
  e _ := h.regular _ _
  b _ := h.regular _ _
  j i := (smooth_component hj (axis i)).continuous.neg
  faraday := faraday h
  ampere x i := by simpa only [one_mul,inv_one] using ampere h x i
  electric_flux := gauss h
  magnetic_flux := gauss_magnetic h

/-- No field, gauge, or field equation occurs among the hypotheses. -/
theorem from_current (hj : ContDiff ℝ ∞ J) (hc : HasCompactSupport J)
    (h : divergence J = 0) :
    MaxwellLaws (electric (causalStrength J)) (magnetic (causalStrength J))
      (current J) (charge J) :=
  all_four (causal_solution hj hc h).1 hj

end
end Theory.Electrodynamics
