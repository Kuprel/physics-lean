import math.BMNTravel
import math.BosonDomain
import math.BosonGraphs
import math.FockMotion

/-!
# Quantizing the opposite traveling modes
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open FiniteBosons DiagonalEnergy

/-- False and true denote the modes +n and −n of one transverse boson.
We use the normal ordered oscillator prescription on this two-mode sector. -/
abbrev Occupation := Counts Bool
abbrev Waves := Fock Bool
def weights (w : ℝ) (_ : Bool) := w
def momenta (n : ℕ) (b : Bool) : ℝ := if b then -(n:ℝ) else n

def Eigen (e : Bool → ℝ) (ψ : Waves) (a : ℝ) :=
  ∃ h : ψ ∈ (free e).domain, free e ⟨ψ,h⟩ = (a:ℂ) • ψ

theorem operators (w : ℝ) (n : ℕ) :
    IsSelfAdjoint (free (weights w)) ∧ IsSelfAdjoint (free (momenta n)) :=
  ⟨self_adjoint _,self_adjoint _⟩

theorem as_number_sum {ψ : Waves} (e : Bool → ℝ) (v : Family ψ) :
    free e ⟨ψ,v.mem e⟩ = ∑ b, (e b:ℂ) • (v b).count := by
  apply lp.ext
  funext m
  exact (free_coord e v m).symm

theorem number_domain {ψ : Waves} {w : ℝ} (hw : 0 < w) :
    ψ ∈ (free (weights w)).domain ↔ Nonempty (Family ψ) :=
  domain_iff (fun _ => hw)

theorem frequency_level (w : ℝ) (m : Occupation) :
    level (weights w) m = w * (m false + m true : ℕ) := by
  simp [level,weights]
  ring

theorem momentum_level (n : ℕ) (m : Occupation) :
    level (momenta n) m = n * ((m false:ℝ) - m true) := by
  simp [level,momenta]
  ring

theorem supported {e : Bool → ℝ} {ψ : Waves} {a : ℝ}
    (h : Eigen e ψ a) {m : Occupation} (hm : ψ m ≠ 0) : level e m = a := by
  obtain ⟨d,q⟩ := h
  have b : (level e m : ℂ) * ψ m = a * ψ m := congrArg (fun x : Waves => x m) q
  exact Complex.ofReal_injective (mul_right_cancel₀ hm b)

def state (m : Occupation) : Waves := ket m 1

theorem state_eigen (e : Bool → ℝ) (m : Occupation) : Eigen e (state m) (level e m) := by
  refine ⟨ket_mem _ m 1,?_⟩
  unfold state
  refine (energy_ket (level e) m 1).trans ?_
  apply lp.ext
  funext i
  rw [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : i = m <;> simp [ket,lp.single_apply,h]

theorem state_norm (m : Occupation) : ‖state m‖ = 1 := by
  simp [state,ket,lp.norm_single]

theorem state_motion (e : Bool → ℝ) (m : Occupation) (t : ℝ) :
    FockMotion.flow (level e) t (state m) =
      QuantumField.phase (t * (-level e m)) • state m :=
  FockMotion.on_ket _ _ _ _

def balanced (a : ℕ) : Occupation := fun _ => a

theorem build_pair :
    Raises false (state (balanced 0)) (state (inc false (balanced 0))) ∧
    Raises true (state (inc false (balanced 0))) (state (balanced 1)) := by
  constructor
  · simpa [state,root,balanced] using raises_ket false (balanced 0)
  · have q : inc true (inc false (balanced 0)) = balanced 1 := by
      funext b
      cases b <;> simp [inc,balanced]
    have t := raises_ket true (inc false (balanced 0))
    rw [q] at t
    simpa [state,root,inc,balanced] using t

end
end Theory.PlaneWave
