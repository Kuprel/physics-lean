import math.BilocalDrive
import math.SqueezePulse

/-!
# Strong Hamiltonian evolution for a quadratic source

Use the full free packet Hamiltonian. The pulse acts through the
closed source graphs defined on the two independent sectors. Only
one normalized mode is driven. The time profile is arbitrary, smooth
and compactly supported.
-/
namespace Theory.BilocalSource
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies Squeezing Stone
open PacketFamily (Act Stationary flow state)
open scoped InnerProductSpace

variable {D : ℕ} {I H K L : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {x : I → H} {α : Act I} {i : I} {f : Prep I → K} {g : Prep I → L}

structure Mode (α : Act I) (x : I → H) (i : I) : Prop where
  unit : ⟪x i,x i⟫_ℂ = 1
  phase : ∀ t : ℝ, x (α.change t i) = QuantumField.phase (-t) • x i

theorem spacing (v : Realizes (D:ℂ)⁻¹ x f) (s : Stationary (SingletFamilies.time α) f)
    (a : Mode α x i) : Spacing (flow s) (level D i (state f)) := by
  intro t k
  rw [level,map_smul,rotated v s (a.phase t),smul_comm]
  rfl

def Scattering (D : ℕ) (x : I → H) (i : I) (s : Stationary (SingletFamilies.time α) f) :=
  Realized (flow s) (up D i (state f)) (down D x i (state f)) (state f vac)

theorem existence (d : 0 < D) (v : Realizes (D:ℂ)⁻¹ x f)
    (s : Stationary (SingletFamilies.time α) f) (a : Mode α x i) : Scattering D x i s := by
  have h := (ladder (realize_space v) d a.unit).realized (spacing v s a)
  rw [zero] at h
  exact h

def response {s : Stationary (SingletFamilies.time α) f} (r : Scattering D x i s) :=
  functional (F := flow s) (A := up D i (state f)) (B := down D x i (state f))
    (Ω := state f vac) r

theorem formula (d : 0 < D) (v : Realizes (D:ℂ)⁻¹ x f)
    (s : Stationary (SingletFamilies.time α) f) (a : Mode α x i)
    (r : Scattering D x i s) {J : Pulse} {l b : ℝ} (h : Covers J l b) :
    response r J = factor D (interaction J.val) l b := by
  have w := (ladder (realize_space v) d a.unit).scatters (spacing v s a) h
  rw [zero] at w
  exact (functional_spec _ J).unique w (dual (realize_space v) i)

theorem normalized (d : 0 < D) (v : Realizes (D:ℂ)⁻¹ x f)
    (s : Stationary (SingletFamilies.time α) f) (a : Mode α x i)
    (r : Scattering D x i s) : response r silent = 1 :=
  (formula d v s a r (l := 0) (b := 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩).trans
    (factor_initial _ _ _)

theorem probability (d : 0 < D) (v : Realizes (D:ℂ)⁻¹ x f)
    (s : Stationary (SingletFamilies.time α) f) (a : Mode α x i)
    (r : Scattering D x i s) (u : ℝ) :
    ‖response r (resonant u)‖^2 = (Real.cosh u ^ D)⁻¹ := by
  rw [formula d v s a r (resonant_cover u)]
  exact resonant_probability D u

theorem coincide (d : 0 < D) (v : Realizes (D:ℂ)⁻¹ x f) (w : Realizes (D:ℂ)⁻¹ x g)
    (s : Stationary (SingletFamilies.time α) f) (t : Stationary (SingletFamilies.time α) g)
    (a : Mode α x i) (r : Scattering D x i s) (p : Scattering D x i t) (J : Pulse) :
    response r J = response p J := by
  obtain ⟨_,_,_,h⟩ := covers J
  rw [formula d v s a r h,formula d w t a p h]

end
end Theory.BilocalSource
