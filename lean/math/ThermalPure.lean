import math.ThermalMetric
import math.ThermalMean

/-!
# Energy eigenstates and the BTZ metric

A single occupied mode on either side gives a spatially constant
stress. The charges read from the induced metric coincide with the
two diagonal generators of the counted system.
-/
namespace Theory.ThermalCircle.Wave
noncomputable section
set_option autoImplicit false
open Real AdSCylinder Finset

variable {d e m : ℕ} {L : ℝ}

def basis (i : Fin d) : Vector d := fun j => if j = i then 1 else 0

theorem normalized (i : Fin d) : normSq (basis i) = 1 := by
  rw [normSq,sum_eq_single_of_mem i (mem_univ _)]
  · simp [basis]
  intro j _ h
  simp [basis,h]

theorem diagonal (z : ℝ) (i : Fin d) : energyMean z (basis i) = z + frequency i.val := by
  rw [energyMean,sum_eq_single_of_mem i (mem_univ _)]
  · simp [basis]
  intro j _ h
  simp [basis,h]

theorem constant (z : ℝ) (i : Fin d) (x : ℝ) :
    stress z (basis i) x = z + frequency i.val := by
  rw [stress_eq,current,sum_eq_single_of_mem i (mem_univ _)]
  · rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [basis,beat,phase,pairWeight]
    intro j _ h
    simp [beat,basis,h]
  intro j _ h
  simp [beat,basis,h]

theorem pure (hL : L ≠ 0) (G z w : ℝ) (i : Fin d) (j : Fin e) :
    solution hL G z w (basis i) (basis j) =
      constantSolution hL (4*G/L * (w + frequency j.val)) (4*G/L * (z + frequency i.val)) := by
  unfold solution constantSolution
  congr 1
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (funext fun x => congrArg (4*G/L * ·) (constant w j x)))
    (Subtype.ext (funext fun x => congrArg (4*G/L * ·) (constant z i x)))

def eigen (hL : L ≠ 0) (G : ℝ) (u : System m) (i : Fin d) (j : Fin e) :=
  solution hL G (offsets u).1 (offsets u).2 (basis i) (basis j)

theorem charge_pair (hL : L ≠ 0) (G E F : ℝ) :
    BTZQuotient.left L G (mass L E F) (angular E F) = 4*G/L * F ∧
    BTZQuotient.right L G (mass L E F) (angular E F) = 4*G/L * E := by
  unfold BTZQuotient.left BTZQuotient.right mass angular
  constructor <;> field_simp <;> ring

theorem eigen_eq (hL : L ≠ 0) (G : ℝ) (u : System m) (i : Fin d) (j : Fin e) :
    let E := plus (m+1) (active u i.val j.val)
    let F := minus (m+1) (active u i.val j.val)
    eigen hL G u i j =
      constantSolution hL (BTZQuotient.left L G (mass L E F) (angular E F))
        (BTZQuotient.right L G (mass L E F) (angular E F)) := by
  simp only [eigen,pure,(charge_pair hL G _ _).1,(charge_pair hL G _ _).2,
    (active_energy u _ _).1,(active_energy u _ _).2]

theorem eigen_metric (hL : L ≠ 0) (G : ℝ) (u : System m) (i : Fin d) (j : Fin e)
    (z : Cylinder) :
    let E := plus (m+1) (active u i.val j.val)
    let F := minus (m+1) (active u i.val j.val)
    let A := Matrix.diagonal ![L,1,1]
    metricTensor (eigen hL G u i j) z =
      A.transpose * BTZ.metric (L⁻¹ ^ 2) (8*G*mass L E F) (4*G*angular E F)
        (L*exp z.2.2) * A := by
  rcases z with ⟨x,t,q⟩
  rw [eigen_eq]
  exact charge_metric hL _ _ _ _ _ _

end
end Theory.ThermalCircle.Wave
