import math.BMNThreeExample

/-! # What the two-particle cyclic spectrum says about a constant dressing phase -/
namespace CheckBMNThree
set_option autoImplicit false
open Theory.PlaneWave Theory.PlaneWave.ThreeLoop Filter Topology Set

theorem shortest (t b : ℝ) :
    (Spectrum 2 t b ↔ b = 0 ∨ b = 12*t-48*t^2+336*t^3) ∧
    (FromDiagrams 2 1 t b ↔ b = 0 ∨ b = 12*t-48*t^2+336*t^3) :=
  ⟨four_spectrum t b,four_direct 1 t b⟩

theorem competing :
    Bethe.thirdCoeff 2 1 0 = 336*factor 2^3 ∧
    Bethe.thirdCoeff 2 1 1 = 264*factor 2^3 := by
  constructor <;> rw [(Bethe.four_coefficients _).2.2] <;> norm_num

theorem arbitrary_length (J : ℕ) (h : 2 ≤ J) (d : ℝ) (hd : d ∈ Icc 0 1) :
    Fits (fun g => FromDiagrams J 1 (factor J*g)) J 1 d ↔ d = 0 :=
  superspace (by decide) h hd

theorem no_fixed_phase {J n : ℕ} {g d : ℝ} (hg : 0 < g)
    (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    ¬ (Fits (fun z => FromDiagrams J 1 (factor J*z)) J n d ∧
      ∃ b, Sphere.Response g n b ∧
        Tendsto (fun K : ℕ => K*(Bethe.level K n g d-bulkEnergy g n)) atTop (𝓝 b)) := by
  rw [superspace hn h hd,Bethe.string_iff hg hd hn]
  rintro ⟨rfl,e⟩
  exact zero_ne_one e

#print axioms direct_local
#print axioms ThreeLoop.commutator
#print axioms spectrum_iff
#print axioms ThreeLoop.residual
#print axioms certified
#print axioms every_branch
#print axioms real_enclosure
#print axioms Model.coefficients
#print axioms Model.select
#print axioms direct_iff
#print axioms schemes
#print axioms first_test
#print axioms cubic_rates
#print axioms shortest
#print axioms competing
#print axioms arbitrary_length
#print axioms no_constant
#print axioms no_cutoff
#print axioms no_fixed_phase

end CheckBMNThree
