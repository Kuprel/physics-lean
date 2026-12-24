import math.ColourSinglets
import physics.ExperimentalConditions
import physics.ChargeReadings

/-! # Singlets and global phase changes for the scanned population -/
namespace Theory.ChargeApplications
noncomputable section
open Charges ChiralCharges ExperimentalConditions FamilyReadings ChargeTests PolarizationRates
open ColourSinglets ColourSinglets.Flavour

variable {l : List Kind}

/-- Any identification of the scanned list with a family gives the same
two singlet eigenvalues, independent of the order of the multiplets. -/
theorem nucleons {A B : ArrayProbe} (scan : FamilyScan l) {m : ℕ} (hm : 0 < m)
    (lab : TorusReadings.Paired A B (copies m l)) :
    (∃ q e, l.Perm (family q e)) ∧ ∀ q e, l.Perm (family q e) →
      total q ![u,u,d] ColourSinglets.singlet = ColourSinglets.singlet ∧
      total q ![u,d,d] ColourSinglets.singlet = 0 := by
  exact ⟨fermion_family scan,fun _ _ p =>
    observed ((consistent_perm p).mp (TorusReadings.cancellation scan hm lab))⟩

open QEDGauge ChargeReadings PhysicalInputs

/-- For a nonzero scanned coupling a global phase change gives another polynomial solution with exactly the
same nonzero field strength. `QEDGauge.maxwell_dirac_gauge` treats local phases. -/
theorem phase (h : FamilyScan l) (e : ℝ) (he : 0 < e) :
    ∃ q : ℝ, (∀ i < 3, paired l 3 i q) ∧ Charged (e*q) ∧
      MaxwellDirac polyD polyConst polyConj (e*q) 0 (examplePotential (e*q)) exampleSpinor ∧
      Maxwell.fieldStrength polyD (examplePotential (e*q)) ≠ 0 ∧
      ∀ χ u, PhaseLaw polyD (polyConst (Complex.I * (e*q : ℝ))) χ u →
        polyConj u * u = 1 →
        MaxwellDirac polyD polyConst polyConj (e*q) 0
          (examplePotential (e*q) + Maxwell.grad polyD χ) (u • exampleSpinor) ∧
        Maxwell.fieldStrength polyD (examplePotential (e*q) + Maxwell.grad polyD χ) =
          Maxwell.fieldStrength polyD (examplePotential (e*q)) := by
  obtain ⟨q,pair,hq,sol,_,field,_,transform⟩ := maxwell_dirac h e he
  exact ⟨q,pair,hq,sol,field,fun χ u law unit =>
    ⟨transform χ u law unit,field_unchanged polyD polyD_commuting _ χ⟩⟩

end
end Theory.ChargeApplications
