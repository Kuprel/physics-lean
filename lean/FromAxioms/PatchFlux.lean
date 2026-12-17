import FromAxioms.UpperNullEntropy

/-!
# Vacuum subtraction on a null patch

After integration over the moving transverse patch, the modular energy
is the first moment of the flux above the cut. Split off the tail at
any positive section. The energy of the fixed part is a constant.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open Filter Topology MeasureTheory Set Real

def modularEnergy (ℏ k : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  k + (2*π/ℏ) * ∫ x in Ioi t, (x-t)*F x

def subtracted (ℏ k : ℝ) (F D : ℝ → ℝ) (t : ℝ) := modularEnergy ℏ k F t - D t

theorem subtracted_boost {F : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (c : Continuous F)
    (i : IntegrableOn F (Ioi u)) (j : IntegrableOn (fun x => x*F x) (Ioi u))
    (ℏ k : ℝ) (D : ℝ → ℝ) :
    ∃ a b v, D =ᶠ[𝓝 0] fun t => boost F ℏ a b v t - subtracted ℏ k F D t := by
  refine ⟨k + (2*π/ℏ)*(∫ x in Ioi u, x*F x), -(2*π/ℏ)*(∫ x in Ioi u, F x),u,?_⟩
  filter_upwards [gt_mem_nhds hu] with t ht
  have l : IntegrableOn (fun x => (x-t)*F x) (Ioi u) := by
    simp only [sub_mul]
    exact j.sub (i.const_mul t)
  have m : IntegrableOn (fun x => (x-t)*F x) (Ioc t u) :=
    ((continuous_id'.sub continuous_const).mul c).integrableOn_Ioc
  have e := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi m l
  rw [Ioc_union_Ioi (le_max_right t u),min_eq_left ht.le] at e
  have q : (∫ x in Ioi u, (x-t)*F x) = (∫ x in Ioi u, x*F x) - t*(∫ x in Ioi u, F x) := by
    simp only [sub_mul]
    rw [integral_sub j (i.const_mul t),integral_const_mul]
  rw [subtracted,modularEnergy,e,q,boost,intervalIntegral.integral_of_le ht.le]
  ring

end
end FromAxioms.CutEntropy
