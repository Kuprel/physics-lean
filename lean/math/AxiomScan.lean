import Lean
import Batteries.Tactic.OpenPrivate

/-!
# Axioms of many declarations

A tool for the audits in `checks`. It contains no mathematics.

`Lean.collectAxioms` forgets its results after every call, so a loop over thousands of declarations
reads the proof terms of Mathlib thousands of times. A scan keeps the results between the calls.
It uses the same search as `Lean.collectAxioms`, and `lake collect-axioms` shares results in the
same way.
-/

namespace Theory

open Lean
open private Lean.CollectAxioms.runM Lean.CollectAxioms.collectAndGet from Lean.Util.CollectAxioms

/-- Start a scan of an environment. The result maps a declaration to the axioms it depends on.
It fails for a declaration whose proof, or a proof it depends on, was not loaded. -/
def axiomScan (env : Environment) : BaseIO (Name → IO (Array Name)) := do
  let env := env.setExporting false
  let state ← IO.mkRef (Lean.CollectAxioms.runM env get)
  return fun n => do
    unless env.contains n do throw <| IO.userError s!"Unknown declaration {n}"
    let found ← state.modifyGet fun s => Lean.CollectAxioms.runM env do
      set s
      let found ← Lean.CollectAxioms.collectAndGet n
      return (found, ← get)
    unless found.unresolved.isEmpty do
      throw <| IO.userError s!"{n} depends on proofs that are not loaded: {found.unresolved}"
    return found.axioms

end Theory
