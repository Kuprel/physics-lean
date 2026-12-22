import physics.BMNDiagramCoefficient
import physics.BMNFourExample
import physics.BMNWrapWorldsheet

/-!
# Testing the graph prediction against the two-particle spectrum
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology ThreeLoop

variable {J n : ℕ} {f x : ℝ → ℝ}

/-- Any fixed positive allowed mode recovers exactly the coefficient
selected by the two diagrams. The basis parameter on the ring can be
arbitrary, including one different from the graph scheme. -/
theorem same_selection (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) (b δ : ℝ) :
    FourLoop.Passes J n b δ ↔ ∃ s, Fits b s := by
  rw [determined,beta_eq,FourLoop.passes_iff hJ hn h]
  rfl

theorem all_modes (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) :
    Fits beta parameter ∧ ∀ δ, FourLoop.Passes J n beta δ := by
  rw [beta_eq]
  exact ⟨diagrams,fun δ => (same_selection hJ hn h _ δ).mpr ⟨_,diagrams⟩⟩

theorem all_branches (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) {δ : ℝ}
    (hf : Path (FourLoop.Level J beta δ) J n f)
    (s : ∀ᶠ g in 𝓝[>] 0, BES.Solution J n g (x g)) :
    Tendsto (fun g => (f g-(Bethe.energy J g (x g)-2))/g^4) (𝓝[>] 0) (𝓝 0) :=
  (FourLoop.match_iff hJ hn h hf s).mpr beta_eq

theorem five (δ t b : ℝ) :
    FourLoop.Spectrum 3 beta δ t b ↔
      b=0 ∨ b=8*t-24*t^2+136*t^3-(920+128*BES.zetaSum 3)*t^4 := by
  rw [FourLoop.five_spectrum,FourLoop.energy5,beta_eq]
  ring_nf

/-- The four-site calculation still uses the separate wrapping operators
and their subtraction scheme. Only β is supplied by the graph limit. -/
theorem four (η t b : ℝ) :
    Wrapping.Spectrum beta (-4) η (BES.zetaSum 3) (BES.zetaSum 5) 1 t b ↔
      b=0 ∨ b=energy4 t + Wrapping.stringCoeff*t^4 := by
  rw [Wrapping.coefficients_equal,beta_eq]
  exact Wrapping.physical_spectrum η t b

end
end Theory.PlaneWave.Diagram
