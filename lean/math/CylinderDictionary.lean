import math.CylinderDynamics

/-!
# The scalar packet dictionary

A fixed unitary acts on the two generated sectors. It transports the
full Hamiltonian graph and all packet transitions. Sources here drive
finite lists of these bounded transitions with compact smooth time profiles.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open PacketFamily HamiltonianDictionary
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {p : ℕ} {f : Option Site → H}

theorem fixed_vacuum (h : Stationary translations (evolve p f)) (u : ℝ) :
    (flow h).U u (state (evolve p f) none) = state (evolve p f) none :=
  flow_state h u none

omit [CompleteSpace H] in
theorem norm_vacuum (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) :
    ‖evolve p f none‖ = 1 := by
  have h : ⟪f none,f none⟫_ℂ = 1 := e none none
  change ‖f none‖ = 1
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h, RCLike.one_re, Real.sqrt_one]

def correspondence (p : ℕ) : space (inside p) ≃ₗᵢ[ℂ] space (outside p) :=
  (unitary (timed_match p)).choose

theorem send_state (p : ℕ) (i : Preparation) :
    correspondence p (state (inside p) i) = state (outside p) i :=
  (unitary (timed_match p)).choose_spec i

theorem send_time (p : ℕ) (t : ℝ) (x : space (inside p)) :
    correspondence p ((flow (inside_stationary p)).U t x) =
      (flow (outside_stationary p)).U t (correspondence p x) :=
  PacketFamily.time (inside_stationary p) (outside_stationary p) (send_state p) t x

theorem send_generator (p : ℕ) :
    Conjugates (Stone.generator (flow (inside_stationary p)))
      (Stone.generator (flow (outside_stationary p))) (correspondence p) :=
  generators (inside_stationary p) (outside_stationary p) (send_state p)

theorem send_transition (p : ℕ) (i : Preparation × Preparation) (x : space (inside p)) :
    correspondence p (transition (inside p) i x) =
      transition (outside p) i (correspondence p x) :=
  observables (send_state p) i x

theorem unforced (p : ℕ) :
    amplitude (inside_stationary p) none (silent Preparation) = 1 ∧
    amplitude (outside_stationary p) none (silent Preparation) = 1 :=
  ⟨normalized _ _ (norm_vacuum (interior_gram p)),
    normalized _ _ (norm_vacuum (boundary_gram p))⟩

theorem send_source (p : ℕ) (J : Pulse Preparation) :
    amplitude (inside_stationary p) none J = amplitude (outside_stationary p) none J :=
  sources (inside_stationary p) (outside_stationary p) (send_state p) none J

theorem scalar_dictionary (p : ℕ) :
    CyclicDictionary.Duality (state (inside p) none) (state (outside p) none)
      (action (flow (inside_stationary p))) (action (flow (outside_stationary p)))
      (fun i => transition (inside p) i) (fun i => transition (outside p) i)
      (amplitude (inside_stationary p) none) (amplitude (outside_stationary p) none) :=
  ⟨correspondence p, send_state p none, send_time p, send_transition p, send_source p⟩

end
end Theory.Cylinder

