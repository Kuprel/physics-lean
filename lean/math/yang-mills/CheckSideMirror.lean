import CheckSeam
import CheckWallResponse

/-!
# Orthogonal reflection tests under the same Wilson probability

A permutation of coordinate axes can reverse the conventional order of
the two directions on a plaquette. This inverts the plaquette and leaves
its real trace unchanged. Reflection positivity is therefore available
after changing the normal axis and translating the reflecting plane.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
noncomputable section
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
variable (σ : Equiv.Perm Axis)

def sites (l : ℕ+) : Site l ≃ Site l where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem sites_step (x : Site l) (i : Axis) :
    sites σ l (x + Pi.single i 1) = sites σ l x + Pi.single (σ i) 1 := by
  funext j
  by_cases b : j = σ i
  · subst j; simp [sites]
  have h : σ.symm j ≠ i := fun e => b (σ.symm_apply_eq.mp e)
  simp [sites,Pi.single_eq_of_ne h,Pi.single_eq_of_ne b]

def directionsMap (p : Directions) : Directions :=
  if h : σ p.val.1 < σ p.val.2 then ⟨(σ p.val.1,σ p.val.2),h⟩
  else ⟨(σ p.val.2,σ p.val.1),lt_of_le_of_ne (le_of_not_gt h)
    (Ne.symm (σ.injective.ne p.property.ne))⟩

theorem directions_left (p : Directions) :
    directionsMap σ.symm (directionsMap σ p) = p := by
  rcases p with ⟨⟨i,j⟩,h⟩
  change i < j at h
  by_cases e : σ i < σ j
  · simp [directionsMap,e,h]
  simp [directionsMap,e,h.not_gt]

def directions : Directions ≃ Directions where
  toFun := directionsMap σ
  invFun := directionsMap σ.symm
  left_inv := directions_left σ
  right_inv := directions_left σ.symm

def links (g : GaugeGroup) (l : ℕ+) : C(Configuration g l,Configuration g l) :=
  ⟨rearrange ((sites σ l).prodCongr σ),continuous_pi fun _ => continuous_apply _⟩

theorem face_eq (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette (links σ g l U) x i j = plaquette U (sites σ l x) (σ i) (σ j) := by
  simp only [YangMills.plaquette,links,ContinuousMap.coe_mk,rearrange,Equiv.prodCongr_apply,Prod.map_apply,sites_step]

theorem face_swap (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette U x j i = (plaquette U x i j)⁻¹ := by
  simp only [YangMills.plaquette,mul_inv_rev,inv_inv,mul_assoc]

theorem face_cost (U : Configuration g l) (p : Mirror.Face l) :
    cost (links σ g l U) p = cost U (((sites σ l).prodCongr (directions σ)) p) := by
  rcases p with ⟨x,⟨⟨i,j⟩,h⟩⟩
  simp only [cost,face_eq,Equiv.prodCongr_apply,Prod.map_apply,directions,Equiv.coe_fn_mk,directionsMap]
  by_cases e : σ i < σ j
  · simp only [dite_eq_left e]
  rw [dite_eq_right e]
  simp only [face_swap U _ (σ i) (σ j),(colour g).inverse]

theorem energy_eq (U : Configuration g l) :
    wilsonEnergy (links σ g l U) = wilsonEnergy U := by
  rw [energy,energy,← ((sites σ l).prodCongr (directions σ)).sum_comp (cost U)]
  exact Finset.sum_congr rfl (fun p _ => face_cost σ U p)

variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

theorem links_law (l : ℕ+) :
    MeasurePreserving (links σ g l) (wilsonLaw g l β ν) (wilsonLaw g l β ν) := by
  rw [law_eq]
  apply tilt_preserving _ _ _ (rearrange_haar ν ((sites σ l).prodCongr σ))
  intro U
  rw [weight,weight,← energy_eq σ U]

def frame (g : GaugeGroup) (z : Site l) :=
  (links σ g l).comp (shifted g z)

/-- The detector pair consists of one function read in the new
coordinates and its image through the coordinate plane. -/
def Paired (T : ℕ) (a b : C(Configuration g l,ℂ)) : Prop :=
  ∃ (z : Site l) (f : C(Configuration g l,ℂ)), InSlab T f ∧
    a = f.comp (frame σ g z) ∧ b = (f.comp (reversal g l)).comp (frame σ g z)

theorem paired_nonneg (h : l.val = 2*T) {a b : C(Configuration g l,ℂ)}
    (p : Paired σ T a b) : 0 ≤ moment (wilsonLaw g l β ν) a b := by
  obtain ⟨z,f,w,rfl,rfl⟩ := p
  let F := fun U => star (f (reversal g l U)) * f U
  have c : Continuous F := ((f.continuous.comp (reversal g l).continuous).star).mul f.continuous
  have m : MeasurePreserving (frame σ g z) (wilsonLaw g l β ν) (wilsonLaw g l β ν) :=
    (links_law σ ν β l).comp (shift_law ν z β)
  have e := integral_map (μ:=wilsonLaw g l β ν) m.measurable.aemeasurable
    c.aestronglyMeasurable
  rw [m.map_eq] at e
  apply (reflection_positive ν β h f w).trans_eq
  change (∫ U, F U ∂wilsonLaw g l β ν).re = _
  rw [e]
  unfold moment
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun U => mul_comm _ _

end SideMirror
end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.links_law
#print axioms WilsonPublicCheck.SideMirror.paired_nonneg
