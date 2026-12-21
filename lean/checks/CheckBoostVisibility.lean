import checks.CheckBoostContinuous
import checks.CheckBoostThreshold

/-!
# Any positive-measure set above threshold is visible to some state

Assume every vector misses a Borel set. By Fubini, for almost every
joint momentum the boost orbit misses the set for almost every
rapidity. Differentiability and the range of that orbit then give
a null set on the entire energy ray above that momentum.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis

variable {S : Set ℝ}

theorem missed_orbits (h : T.Reconstructed) (m : MeasurableSet S)
    (d : ∀ v : T.H.carrier, energyLaw T v S = 0) (v : T.H.carrier) :
    ∀ᵐ p ∂T.theory.energyMomentum.diagonal v, ∀ᵐ s ∂(volume : Measure ℝ), energy s p ∉ S := by
  apply (Measure.ae_ae_comm (p := fun s z => energy s z ∉ S)
    (continuous_energy.measurable m.compl)).mp
  apply ae_of_all
  intro s
  have k := d (U T (-s) v)
  rw [moved_energy h,Measure.map_apply (continuous_at_fixed s).measurable m] at k
  exact measure_eq_zero_iff_ae_notMem.mp k

theorem missed_tail {p : Spacetime} (a : 0 < time p) {r : ℝ} (b : time p ≤ r)
    (k : ∀ᵐ s ∂(volume : Measure ℝ), energy s p ∉ S) : volume (S ∩ Ici r) = 0 := by
  let f (s : ℝ) := energy s p
  have w : volume (f ⁻¹' S) = 0 := measure_eq_zero_iff_ae_notMem.mpr k
  have c : Differentiable ℝ f := fun x => (energy_deriv p x).differentiableAt
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume c.differentiableOn w)
  rintro x ⟨u,q⟩
  obtain ⟨s,e⟩ := sweep (p := p) a (b.trans q)
  exact ⟨s,show energy s p ∈ S from e.symm ▸ u,e⟩

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (m : MeasurableSet S)
  (d : ∀ v : M.hierarchy.H.carrier, energyLaw M.hierarchy v S = 0)
include m d

theorem missed_above {r : ℝ} (u : threshold M < r) : volume (S ∩ Ici r) = 0 := by
  obtain ⟨e,k,a⟩ := exists_lt_of_csInf_lt (nonempty M) u
  have y : e ∈ energies M.hierarchy := by
    rw [← generator_spectrum M.properties.1]
    exact k.1
  obtain ⟨v,z,j,l⟩ := momentum_below y k.2 a
  have b := (Measure.mem_support_iff_forall _).mp j (time ⁻¹' Ioo 0 r)
    ((show Continuous time by unfold time; fun_prop).continuousAt (isOpen_Ioo.mem_nhds l))
  by_contra p
  apply b.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [missed_orbits M.properties.1 m d v] with x w q
  exact p (missed_tail q.1 q.2.le w)

theorem missed (p : S ⊆ Ioi (threshold M)) : volume S = 0 := by
  let r (n : ℕ) := threshold M + 1/((n:ℝ)+1)
  have k (n : ℕ) : threshold M < r n := lt_add_of_pos_right _ (by positivity)
  apply measure_mono_null _ (measure_iUnion_null fun n => missed_above M m d (k n))
  intro x hx
  obtain ⟨n,l⟩ := exists_nat_one_div_lt (sub_pos.mpr (show threshold M < x from p hx))
  exact mem_iUnion.mpr ⟨n,hx,show r n ≤ x by unfold r; linarith only [l]⟩

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.missed_orbits
#print axioms WilsonPublicCheck.Motion.missed_tail
#print axioms WilsonPublicCheck.Motion.missed_above
#print axioms WilsonPublicCheck.Motion.missed
