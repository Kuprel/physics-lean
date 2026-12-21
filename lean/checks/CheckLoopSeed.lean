import CheckPlaneSteps
import math.GibbsCost

/-!
# The elementary Wilson loop tends to one uniformly in the volume

A small neighborhood of the group identity controls every plaquette
if all links lie in it. The energy bound costs the negative logarithm
of its probability four times per lattice site. Translation invariance
alone turns the resulting energy density into a bound on each face.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open Real
attribute [local instance] Mirror.periodic_prob
variable {g : GaugeGroup} {l : ℕ+} (ν : Measure g.image) [IsProbabilityMeasure ν]
  [ν.IsHaarMeasure] (β : ℝ)

theorem face_cont (p : Face l) : Continuous fun U : Configuration g l => cost U p := by
  unfold cost
  exact continuous_const.sub ((colour g).cont_trace.comp (by unfold plaquette; fun_prop))

theorem energy_cont (g : GaugeGroup) (l : ℕ+) : Continuous (wilsonEnergy (g := g) (l := l)) := by
  simp_rw [funext (fun U : Configuration g l => Mirror.energy U)]
  exact continuous_finsetSum _ (fun p _ => face_cont p)

theorem cost_nonneg (U : Configuration g l) (p : Face l) : 0 ≤ cost U p :=
  sub_nonneg.mpr (abs_le.mp ((colour g).bound _)).2

theorem near_one {ε : ℝ} (e : 0 < ε) :
    ∃ S : Set g.image, MeasurableSet S ∧ 0 < ν.real S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, 1-(colour g).trace (a*(b*(c⁻¹*d⁻¹))) ≤ ε := by
  let f := fun z : g.image × g.image × g.image × g.image =>
    1-(colour g).trace (z.1*(z.2.1*(z.2.2.1⁻¹*z.2.2.2⁻¹)))
  have h : Continuous f := continuous_const.sub ((colour g).cont_trace.comp (by fun_prop))
  have p : f (1,1,1,1) < ε := by simpa [f,(colour g).identity] using e
  obtain ⟨A,a,B,b,u⟩ := mem_nhds_prod_iff.mp (h.continuousAt.preimage_mem_nhds (gt_mem_nhds p))
  obtain ⟨C,c,D,d,v⟩ := mem_nhds_prod_iff.mp b
  obtain ⟨E,i,F,j,w⟩ := mem_nhds_prod_iff.mp d
  obtain ⟨S,s,m,t⟩ := mem_nhds_iff.mp (inter_mem a (inter_mem c (inter_mem i j)))
  have r := ν.measure_pos_of_mem_nhds (m.mem_nhds t)
  refine ⟨S,m.measurableSet,ENNReal.toReal_pos r.ne' (measure_ne_top _ _),?_⟩
  intro x hx y hy z hz q hq
  exact le_of_lt (show f (x,y,z,q) < ε from
    u ⟨(s hx).1,v ⟨(s hy).2.1,w ⟨(s hz).2.2.1,(s hq).2.2.2⟩⟩⟩)

theorem uniform_energy {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ+,
      (∫ U, wilsonEnergy U ∂wilsonLaw g n b ν) ≤ ε*Fintype.card (Site n) := by
  let d : ℝ := Fintype.card Directions
  let η := ε/(2*(d+1))
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have p : 0 < η := by unfold η; positivity
  obtain ⟨S,m,r,v⟩ := near_one ν p
  have h : d * η ≤ ε/2 := by
    unfold η
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (-8*log (ν.real S)/ε)] with b bp u
  intro n
  let E : C(Configuration g n,ℝ) := ⟨_,energy_cont g n⟩
  let M : ℝ := Fintype.card (Site n)
  have mp : 0 ≤ M := Nat.cast_nonneg _
  have a (U : Configuration g n) (w : ∀ i, U i ∈ S) : E U ≤ ε/2*M := by
    change wilsonEnergy U ≤ _
    rw [Mirror.energy]
    have k (q : Face n) : cost U q ≤ η := v _ (w _) _ (w _) _ (w _) _ (w _)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun q _ => k q)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Face,Fintype.card_prod,Nat.cast_mul]
    change M*d*η ≤ ε/2*M
    rw [mul_assoc,mul_comm M]
    exact mul_le_mul_of_nonneg_right h mp
  have z := GibbsCost.product_bound (density (action g n b)) E
    (fun x => weight x b) ν m r bp.le a
  simp only [Fintype.card_prod,Axis,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at z
  rw [law_eq]
  apply le_of_mul_le_mul_left _ bp
  refine z.trans ?_
  have k := (div_le_iff₀ e).mp u
  change b*(ε/2*M) - M*4*log (ν.real S) ≤ b*(ε*M)
  linarith only [mul_le_mul_of_nonneg_right k mp]

theorem single_bound (a : Directions) :
    Fintype.card (Site l) * (∫ U, cost U (0,a) ∂wilsonLaw g l β ν) ≤
      ∫ U, wilsonEnergy U ∂wilsonLaw g l β ν := by
  let μ := wilsonLaw g l β ν
  have k (x : Site l) : (∫ U, cost U (x,a) ∂μ) = ∫ U, cost U (0,a) ∂μ := by
    have v := integral_map (μ := μ) (shift_law ν x β).measurable.aemeasurable
      (face_cont (g:=g) (0,a)).aestronglyMeasurable
    rw [(shift_law ν x β).map_eq] at v
    rw [v]
    apply integral_congr_ae
    filter_upwards with U
    simp only [cost,plaquette,shifted,ContinuousMap.coe_mk,slide,Equiv.coe_fn_mk,zero_add]
    simp only [add_comm x]
  have c : Continuous (fun U : Configuration g l => ∑ x : Site l, cost U (x,a)) :=
    continuous_finsetSum _ (fun x _ => face_cont _)
  have v : (∫ U, ∑ x : Site l, cost U (x,a) ∂μ) ≤ ∫ U, wilsonEnergy U ∂μ := by
    apply integral_mono (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((energy_cont g l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro U
    rw [Mirror.energy,Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (fun j _ => cost_nonneg U (x,j)) (Finset.mem_univ a)
  rw [integral_finsetSum _ (fun x _ =>
    (face_cont (g:=g) (x,a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at v
  simp only [k,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
  exact v

theorem uniform_face {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ (n : ℕ+) (a : Directions),
      (∫ U, cost U (0,a) ∂wilsonLaw g n b ν) ≤ ε := by
  filter_upwards [uniform_energy ν e] with b p
  intro n a
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Site n):ℝ) by positivity)
  rw [mul_comm _ ε]
  exact (single_bound ν b a).trans (p n)

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.face_cont
#print axioms WilsonPublicCheck.Creutz.energy_cont
#print axioms WilsonPublicCheck.Creutz.cost_nonneg
#print axioms WilsonPublicCheck.Creutz.near_one
#print axioms WilsonPublicCheck.Creutz.uniform_energy
#print axioms WilsonPublicCheck.Creutz.single_bound
#print axioms WilsonPublicCheck.Creutz.uniform_face
