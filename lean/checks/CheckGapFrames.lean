import checks.CheckGapDistance
import checks.CheckBoostTranslation

/-!
# Changing frames without changing the class of test states
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis WilsonTime Real
variable {m a b c r s t : ℝ} {w : Word T}

def transform (T : Hierarchy C) (c : ℝ) (w : Word T) : Word T :=
  w.map fun p => (T.theory.poincare.onLabels (Motion.move T c) p.1,
    T.theory.poincare.onTests (Motion.move T c) p.2)

theorem compact_test (T : Hierarchy C) (c : ℝ) (m : YangMills.TestFunction)
    (h : HasCompactSupport ⇑m) :
    HasCompactSupport ⇑(T.theory.poincare.onTests (Motion.move T c) m) := by
  let E := (ContinuousLinearEquiv.ofUnit (unit c)⁻¹).toHomeomorph
  have e : ⇑(T.theory.poincare.onTests (Motion.move T c) m) = m ∘ E := by
    funext x
    rw [T.theory.poincare.pullback,Motion.move,Homeomorph.apply_symm_apply]
    simp only [sub_zero]
    rfl
  rw [e]
  exact h.comp_homeomorph E

theorem compact_transform (i : CompactWord T w) (c : ℝ) : CompactWord T (transform T c w) := by
  intro p v
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp v
  exact compact_test T c _ (i y k)

theorem vector_transform (h : T.Reconstructed) (c : ℝ) (w : Word T) :
    Motion.U T c (T.theory.fields.vector w).val =
      (T.theory.fields.vector (transform T c w)).val := by
  let g := Motion.move T c
  unfold Motion.U
  induction w with
  | nil => exact h.axioms.w2.vacuumInvariant _
  | cons p w ih =>
    have d : (⟨T.theory.poincare.onStates g (T.theory.fields.vector w).val,
        h.axioms.w2.domainInvariant g (T.theory.fields.vector w).property⟩ :
          T.theory.fields.domain) = T.theory.fields.vector (transform T c w) := Subtype.ext ih
    rw [FieldSystem.vector,h.axioms.w2.fieldCovariance,d]
    rfl

theorem cancel_boost (c : ℝ) (z : Spacetime) : B (-c) (B c z) = z := by
  change (B (-c) * B c) z = z
  rw [← B_add,neg_add_cancel,B_zero]
  rfl

def radial (r s : ℝ) : Spacetime := r • B s (EuclideanSpace.single 0 1)

def factor (s c : ℝ) := room (B (-c) (radial 1 s))

theorem factor_continuous : Continuous (fun p : ℝ × ℝ => factor p.1 p.2) := by
  have u := continuous_B
  unfold factor room time radial
  fun_prop

theorem factor_self (s : ℝ) : factor s s = 1 := by
  rw [factor,radial,one_smul,cancel_boost]
  norm_num [room,time,PiLp.single_apply,timeAxis,Fin.last]

theorem factor_scale (p : 0 ≤ r) (s c : ℝ) :
    room (B (-c) (radial r s)) = r * factor s c := by
  rw [radial,map_smul,factor,radial,one_smul]
  simp only [room,time,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg p,mul_sub]

theorem two_frames (q : a < 1) (s : ℝ) :
    ∃ c : ℝ, c ≠ s ∧ a < factor s c := by
  have h : Continuous (factor s) := by
    exact factor_continuous.comp (f := fun t : ℝ => (s,t)) (by fun_prop)
  have v : ∀ᶠ t in 𝓝 s, a < factor s t := h.continuousAt.eventually
    (lt_mem_nhds (by rwa [factor_self]))
  have y : ∀ᶠ c in 𝓝[≠] s, c ≠ s := self_mem_nhdsWithin
  exact (y.and (v.filter_mono nhdsWithin_le_nhds)).exists

theorem decompose (l : c ≠ s) (t : ℝ) :
    ∃ u v : ℝ, along t = B s (along u) + B c (along v) := by
  have j : sinh (c-s) ≠ 0 := sinh_ne_zero.mpr (sub_ne_zero.mpr l)
  rw [sinh_sub] at j
  refine ⟨t*sinh c/(sinh c*cosh s-cosh c*sinh s),
    -t*sinh s/(sinh c*cosh s-cosh c*sinh s),?_⟩
  ext i
  have v : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases v with rfl|rfl|rfl|rfl
  · simp [BoostAxis.first,along,show Fin.last 3 = (3 : Fin 4) from rfl]
    ring
  · simp [BoostAxis.second,along,show Fin.last 3 = (3 : Fin 4) from rfl]
  · simp [BoostAxis.third,along,show Fin.last 3 = (3 : Fin 4) from rfl]
  simp only [PiLp.add_apply,BoostAxis.last,along,show Fin.last 3 = (3 : Fin 4) from rfl,
    PiLp.single_apply,ite_true,show (0:Fin 4) ≠ 3 by decide,ite_false,mul_zero,add_zero]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff j]
  ring

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.transform
#print axioms WilsonPublicCheck.Charge.compact_test
#print axioms WilsonPublicCheck.Charge.compact_transform
#print axioms WilsonPublicCheck.Charge.vector_transform
#print axioms WilsonPublicCheck.Charge.cancel_boost
#print axioms WilsonPublicCheck.Charge.radial
#print axioms WilsonPublicCheck.Charge.factor
#print axioms WilsonPublicCheck.Charge.factor_continuous
#print axioms WilsonPublicCheck.Charge.factor_self
#print axioms WilsonPublicCheck.Charge.factor_scale
#print axioms WilsonPublicCheck.Charge.two_frames
#print axioms WilsonPublicCheck.Charge.decompose
