import checks.CheckSectorTest

/-!
# Real vacuum expectations and the adjoint of the identity field
-/
namespace WilsonPublicCheck.Sector
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Charge (phase)
open Trace (complexify complexify_eq)
variable (P : Phases T) (i : T.Character)

open scoped ComplexConjugate

theorem real_point (h : T.Reconstructed) (l : T.labels.carrier)
    (a : (phase P i).adjointLabel l = l) (x : Points 1) :
    star (one P i l x) = one P i l x := by
  have c := one_regular P i h l
  have b : (fun t => star (one P i l t)) = one P i l := by
    apply (c.star.ae_eq_iff_eq volume c).mp
    refine ae_eq_of_integral_contDiff_smul_eq c.star.locallyIntegrable c.locallyIntegrable ?_
    intro f d k
    have j := real_mean P i l a (k.toSchwartzMap d)
    rw [Complex.star_def,← integral_conj] at j
    refine Eq.trans (integral_congr_ae ?_) (j.trans (integral_congr_ae ?_))
    · filter_upwards with y
      change f y • star (one P i l y) = conj (one P i l y * (f y:ℂ))
      rw [map_mul,Complex.conj_ofReal,Complex.real_smul,mul_comm]
      rfl
    filter_upwards with y
    change one P i l y * (f y:ℂ) = f y • one P i l y
    rw [Complex.real_smul,mul_comm]
  exact congrFun b x

def traceMean :=
  T.correlation (some i) (fun _ : Fin 1 => ⟨4,T.stressTrace⟩) 0

include P in
theorem mean_fixed (h : T.Reconstructed) : star (traceMean (T:=T) i) = traceMean (T:=T) i := by
  have e : one P i (T.toLabel 4 T.stressTrace) 0 = traceMean (T:=T) i := by
    have u : complexShift 1 (0:Fin 1 → ℝ) 0 = imaginaryTimes 0 := by
      funext j
      simp [complexShift,imaginaryTimes,time]
    unfold one
    rw [u]
    exact (P.source i).euclidean 1 (fun _ => ⟨4,T.stressTrace⟩) 0 (one_order _)
  rw [← e]
  exact real_point P i h _ (P.source i).traceAdjoint _

theorem double_test (f : YangMills.TestFunction) :
    conjugateTest (conjugateTest f) = f := by
  apply SchwartzMap.ext
  intro x
  exact star_star (f x)

theorem unit_fixed :
    (phase P i).adjointLabel (T.toLabel 4 T.unitAtFour) = T.toLabel 4 T.unitAtFour := by
  let A := phase P i
  let l := T.toLabel 4 T.unitAtFour
  by_contra e
  obtain ⟨f,d⟩ := (P.source i).faithful _ (sub_ne_zero.mpr e)
  apply d
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  apply LinearMap.ext
  intro w
  have a (v : A.fields.domain) :
      ⟪v.val,(A.fields.field (A.adjointLabel l) f w).val⟫_ℂ = ⟪v.val,(A.fields.field l f w).val⟫_ℂ := by
    have k := (P.source i).axioms.w1.adjoint l (conjugateTest f) v w
    rw [double_test] at k
    rw [← k]
    unfold A l phase
    rw [(P.source i).unitOperator,(P.source i).unitOperator]
    change ⟪(∫ x, conj (f x)) • v.val,w.val⟫_ℂ = ⟪v.val,(∫ x, f x) • w.val⟫_ℂ
    rw [inner_smul_left,inner_smul_right,integral_conj,starRingEnd_self_apply]
  let z := A.fields.field (A.adjointLabel l) f w - A.fields.field l f w
  have k : ⟪z.val,z.val⟫_ℂ = 0 := by
    change ⟪z.val,(A.fields.field (A.adjointLabel l) f w).val - (A.fields.field l f w).val⟫_ℂ = 0
    rw [inner_sub_right,a,sub_self]
  exact sub_eq_zero.mp (show z = 0 from Subtype.ext (inner_self_eq_zero.mp k))

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.real_point
#print axioms WilsonPublicCheck.Sector.traceMean
#print axioms WilsonPublicCheck.Sector.mean_fixed
#print axioms WilsonPublicCheck.Sector.double_test
#print axioms WilsonPublicCheck.Sector.unit_fixed
