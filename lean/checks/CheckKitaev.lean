import physics.KitaevStrict
import math.AxiomScan

/-!
# Check the Kitaev restoration bounds in isolation

Run `lake env lean checks/CheckKitaev.lean` after `lake build physics.KitaevStrict`.
Check the endpoint using the periodic ring ground predicate, then audit every
declaration in the mathematical modules imported by the proof.
-/

set_option autoImplicit false

open Theory Theory.Kitaev Filter
open scoped Topology

-- This includes the endpoint even for a sequence supplied independently.
example (E : ℕ → ℝ) (hE : ∀ n, ground (n+3) (457/1000) (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 0 < e := by
  obtain ⟨F, e, hF, hlim, hp⟩ := Kitaev457.positive (457/1000) ⟨by norm_num, le_rfl⟩
  have h : E = F := funext fun n => KitaevBound.ground_unique (hE n) (hF n)
  rw [h]
  exact ⟨e, hlim, hp⟩

-- The stronger single-transition hypothesis also fixes the two endpoint phases.
theorem CheckKitaev.endpoints (h : kitaevSupersymmetry) :
    ∃ E F : ℕ → ℝ, ∃ e : ℝ, 0 < e ∧
      (∀ n, Kitaev.ground (n+3) 0 (E n)) ∧
      (∀ n, Kitaev.ground (n+3) (1/2) (F n)) ∧
      Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧
      Tendsto (fun n => F n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,lo,hi,phase⟩ := h
  obtain ⟨E,e,he,lim,pos,_⟩ := phase 0 (by norm_num)
  obtain ⟨F,f,hf,lim',_,zero⟩ := phase (1/2) (by norm_num)
  rw [zero (by linarith)] at lim'
  exact ⟨E,F,e,pos (by linarith),he,hf,lim,lim'⟩

#print axioms Theory.Kitaev457.positive
#print axioms Theory.Kitaev457.first_zero_gt_457
#print axioms Theory.Kitaev457.first_zero_ring
#print axioms Theory.Kitaev457.critical_window

#print axioms Theory.KitaevStrict.restoration
#print axioms Theory.KitaevStrict.first_zero_strict
#print axioms Theory.KitaevStrict.first_zero_target

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    -- The fixed certificates live in physics. No physical premise may enter.
    if #[`physics.Axioms, `physics.ExperimentalConditions].contains mod.module ||
        (`problems).isPrefixOf mod.module || (`checks).isPrefixOf mod.module then
      throwError "Unexpected import {mod.module}"
    unless (`math).isPrefixOf mod.module || (`physics).isPrefixOf mod.module do continue
    modules := modules + 1
    for name in data.constNames, decl in data.constants do
      if decl.isAxiom then throwError "New axiom {name}"
      for ax in ← axiomsOf name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      decls := decls + 1
  if decls == 0 then throwError "Missing Kitaev proofs"
  logInfo m!"Audited {decls} declarations in {modules} project modules"
