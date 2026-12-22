import physics.BMNDiagramPrediction

/-! # Do the particle graphs actually fix the scattering coefficient? -/
namespace CheckBMNDiagram
set_option autoImplicit false
open Theory.PlaneWave Filter Topology

theorem number :
    (Diagram.beta : ℂ) = 4*riemannZeta 3 ∧ 0 < Diagram.beta := by
  rw [Diagram.beta_eq]
  have u := BES.zeta_pos (p := 3) (by decide)
  have w : (BES.zetaSum 3 : ℂ) = riemannZeta 3 := by
    simpa using BES.zeta_identity (p := 3) (by decide)
  exact ⟨by push_cast; rw [w],by positivity⟩

theorem five :
    (∃ s, Diagram.Fits Diagram.beta s) ∧
    (∀ δ, FourLoop.Passes 3 1 Diagram.beta δ) ∧
    ¬(∃ s, Diagram.Fits 0 s) := by
  obtain ⟨p,q⟩ := Diagram.all_modes (J := 3) (n := 1) (by decide) (by decide) (by decide)
  exact ⟨⟨_,p⟩,q,fun z => number.2.ne ((Diagram.determined _).mp z)⟩

/-- Shifting just one master limit leaves a detectable error. -/
theorem unequal (s : ℝ) :
    Tendsto (Diagram.maximal (Diagram.master 0) (fun e => Diagram.master 1 e+s))
      (𝓝[>] 0) (𝓝 (6-8*BES.zetaSum 3)) ↔ s = 0 := by
  have k := Diagram.maximal_limit Diagram.both_limits.1 (Diagram.both_limits.2.add_const s)
  constructor
  · intro h
    linarith [tendsto_nhds_unique h k]
  rintro rfl
  simpa only [add_zero,sub_self,mul_zero] using k

open Lean Elab Command

/- Inspect both types and compiled proof terms. The only shared BES
declarations allowed in the graph calculation implement the real
p-series. A check of the input expression also excludes a zeta value
from the definition of the regulated prediction. -/
run_cmd do
  let env ← getEnv
  for start in [``Diagram.beta, ``Diagram.beta_eq, ``Diagram.fits_iff] do
    let mut seen : NameSet := {}
    let mut todo := #[start]
    let mut i := 0
    while i < todo.size do
      let n := todo[i]!
      i := i+1
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing declaration {n}"
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map
        Expr.getUsedConstants).getD #[]
      for d in deps do
        let u := privateToUserName d
        unless (`Theory).isPrefixOf u do continue
        unless (`Theory.PlaneWave.Diagram).isPrefixOf u do
          if start == ``Diagram.beta ||
              !([``BES.weight, ``BES.weights, ``BES.zetaSum].any (·.isPrefixOf u)) then
            throwError "Unexpected project dependency {u} via {n} from {start}"
        unless seen.contains d do todo := todo.push d
    for required in [``Diagram.integral, ``Diagram.line, ``Diagram.subA, ``Diagram.subB] do
      unless seen.contains required do throwError "{start} is missing {required}"
    IO.println s!"{start} checked across {seen.size} project declarations"

#print axioms Diagram.gamma_error
#print axioms Diagram.ratio_normalized
#print axioms Diagram.bubble_cubic
#print axioms Diagram.graph_unique
#print axioms Diagram.graph_cubic
#print axioms Diagram.fourA_cubic
#print axioms Diagram.maximal_limit
#print axioms Diagram.integrable
#print axioms Diagram.integral_limit
#print axioms Diagram.both_limits
#print axioms Diagram.fits_iff
#print axioms Diagram.beta_eq
#print axioms Diagram.same_selection
#print axioms Diagram.all_modes
#print axioms Diagram.all_branches
#print axioms Diagram.five
#print axioms Diagram.four
#print axioms number
#print axioms five
#print axioms unequal

end CheckBMNDiagram
