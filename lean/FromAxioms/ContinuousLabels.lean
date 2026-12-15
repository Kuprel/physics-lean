import FromAxioms.CircleSpectrum
import FromAxioms.SpinLabels

/-!
# Irreducibility and labels of the continuous-spin family

The radius is detected by null translations and the sign by the
central full turn. A helicity character is constant on translations,
so it cannot have a common coefficient with a positive-radius orbit.
-/

namespace FromAxioms.ContinuousLabels
open MeasureTheory Filter ContinuousSpin SpinIrrep SpinLabels SpinLittle
open scoped ContinuousSpin ENNReal
noncomputable section

theorem packet : ∃ f : Space, f ≠ 0 := by
  have pos : 0 < σ Set.univ := Measure.measure_univ_pos.mpr (NeZero.ne σ)
  have fin : σ Set.univ ≠ ∞ := measure_ne_top _ _
  let f : Fiber := indicatorConstLp 2 MeasurableSet.univ fin 1
  apply ShellPackets.packet ShellPackets.light_region f
  intro e
  have constant : ∀ᵐ z ∂σ, z ∈ Set.univ → f z = 1 := indicatorConstLp_coeFn_mem
  rw [e] at constant
  obtain ⟨z,h,k⟩ := (constant.and (Lp.coeFn_zero ℂ 2 σ)).exists
  exact one_ne_zero ((h (Set.mem_univ z)).symm.trans k : (1:ℂ) = 0)

theorem irreducible {r : ℝ} (hr : 0 < r) (s : Bool) :
    Irreducible (V := Fiber) (μ := ShellMeasure.light) (model r s).U :=
  induced_irreducible (V := Fiber) (model r s) (CircleSpectrum.cyclic hr s)

theorem labels {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (s b : Bool) :
    Equivalent (μ := ShellMeasure.light) (ν := ShellMeasure.light)
      (V := Fiber) (W := Fiber) (model r s).U (model t b).U ↔ r = t ∧ s = b := by
  constructor
  · intro e
    obtain ⟨v,w,x,y,nv,nw,h⟩ := common_coeff (model r s) (model t b) packet e
    change ∀ A, inner ℂ v (D r s A w) = inner ℂ x (D t b A y) at h
    have radius : r = t := by
      by_contra ne
      exact nv (CircleSpectrum.disjoint hr ht.le ne s b v w x y nw h)
    refine ⟨radius,?_⟩
    by_contra flip
    apply nv
    apply CircleSpectrum.cyclic hr s v w nw
    intro A
    have a := h (move 0 0 (2*Real.pi) * A)
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
      sheet,sheet,inner_smul_right,inner_smul_right,← h] at a
    have ne : (if s then (-1:ℂ) else 1) ≠ (if b then (-1:ℂ) else 1) := by
      cases s <;> cases b <;> first | exact (flip rfl).elim | norm_num
    exact of_not_not fun hz => ne (mul_right_cancel₀ hz a)
  · rintro ⟨rfl,rfl⟩
    exact ⟨LinearIsometryEquiv.refl ℂ _,fun _ _ => rfl⟩

theorem zero_shift (u : ℂ) (f : Fiber) : D 0 false (shear u) f = f := by
  apply Lp.ext
  filter_upwards [shear_ae 0 false u f] with z h
  simpa using h

theorem helicity_shift (u : ℂ) (n : ℤ) (x : ℂ) :
    SpinWave.helicity n (shear u) x = x := by
  have e : entry (shear u) = 1 := by simp [shear,entry_move]
  rw [SpinWave.helicity_apply]
  change (entry.toHomUnits (shear u) ^ (-n) : ℂˣ).val * x = x
  rw [Units.val_zpow_eq_zpow_val]
  change entry (shear u) ^ (-n) * x = x
  rw [e,one_zpow,one_mul]

theorem not_helicity {r : ℝ} (hr : 0 < r) (s : Bool) (n : ℤ) :
    ¬ Equivalent (μ := ShellMeasure.light) (V := Fiber)
      (model r s).U (ParticleHilbert.light n) := by
  intro e
  obtain ⟨v,w,x,y,nv,nw,h⟩ := common_coeff (model r s) (lightModel n) packet e
  change ∀ A, inner ℂ v (D r s A w) = inner ℂ x (SpinWave.helicity n A y) at h
  apply nv
  apply CircleSpectrum.cyclic hr s v w nw
  intro A
  have eq := CircleSpectrum.separate hr le_rfl hr.ne' s false v (D r s A w) v (D r s A w)
    (fun u => by
      rw [zero_shift,← Module.End.mul_apply,← map_mul,h,h,map_mul,Module.End.mul_apply,
        helicity_shift])
  rw [L2.inner_def]
  exact integral_eq_zero_of_ae eq

theorem not_massive {m : ℝ} (hm : 0 < m) (n : ℕ) (r : ℝ) (s : Bool) :
    ¬ Equivalent (μ := ShellMeasure.massive hm) (ν := ShellMeasure.light)
      (V := SpinPower.space n) (W := Fiber) (massiveModel hm n).U (model r s).U :=
  fun e => hm.ne' (same_mass hm.le le_rfl (massiveModel hm n).law
    (model r s).law (ShellPackets.rest_packet hm n) e)

end
end FromAxioms.ContinuousLabels
