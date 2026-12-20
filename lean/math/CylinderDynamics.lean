import math.CylinderPowers
import math.PacketFamily
import math.EventFeedbackSpin

/-!
# Independently implemented global time translations

Each insertion creates an evolving packet in its own closed sector.
The lowest phase has energy Δ. Each power of z adds one energy unit.
Only a simultaneous shift of all the preparation times is a symmetry.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open PacketFamily EventGeometry.Feedback
open scoped InnerProductSpace ComplexConjugate

theorem phase_abs (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem phase_pair (t : ℝ) : conj (phase t) * phase t = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, phase_unit, Complex.ofReal_one]

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

def drift (a : ℝ) (s : Site) : Site :=
  ⟨phase a * s.z, by rw [norm_mul, phase_abs, one_mul]; exact s.inside, s.pole⟩

theorem drift_zero (s : Site) : drift 0 s = s := by simp [drift, phase]

theorem drift_add (u v : ℝ) (s : Site) : drift (u+v) s = drift u (drift v s) := by
  simp [drift, phase_sum, mul_assoc]

theorem kernel_shift (u : ℝ) (s t : Site) :
    kernel (drift u s) (drift u t) = kernel s t := by
  have h : ratio (drift u s) (drift u t) = ratio s t := by
    dsimp only [ratio, drift]
    rw [map_mul, mul_mul_mul_comm, phase_pair, one_mul]
  rw [kernel, kernel, h]
  rfl

theorem denominator_ne (s t : Site) :
    1-2*ratio s t*cosine s.pole t.pole+ratio s t^2 ≠ 0 := by
  obtain ⟨x,y,hx,hy,h,k⟩ := roots (ratio s t) (cosine_bound s.pole t.pole)
  have aux (z : ℂ) (hz : ‖z‖ = ‖ratio s t‖) : 1-z ≠ 0 := by
    have hlt := hz.trans_lt (ratio_lt s t)
    intro e
    rw [← sub_eq_zero.mp e, norm_one] at hlt
    exact (lt_irrefl _) hlt
  rw [← h, ← k, show 1-(x+y)+x*y = (1-x)*(1-y) by ring]
  exact mul_ne_zero (aux _ hx) (aux _ hy)

theorem kernel_cont (s t : Site) : Continuous (fun u => kernel s (drift u t)) := by
  apply Continuous.inv₀ _ (fun u => denominator_ne s (drift u t))
  dsimp only [ratio, drift]
  have := phase_cont
  fun_prop

abbrev Preparation := Option (ℝ × Site)

def advance (u : ℝ) : Preparation → Preparation := Option.map (fun i => (u+i.1,i.2))

def translations : Act Preparation where
  change := advance
  zero := by rintro (_ | ⟨a,s⟩) <;> simp [advance]
  add := by rintro u v (_ | ⟨a,s⟩) <;> simp [advance, add_assoc]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def evolve (p : ℕ) (f : Option Site → H) : Preparation → H
  | none => f none
  | some (a,s) => phase a ^ (p+2) • f (some (drift a s))

def timeKernel (p : ℕ) : Preparation → Preparation → ℂ
  | none, none => 1
  | some (a,s), some (b,t) =>
      conj (phase a ^ (p+2)) * (phase b ^ (p+2) * kernel (drift a s) (drift b t) ^ (p+2))
  | _, _ => 0

variable {p : ℕ} {f : Option Site → H}

theorem evolve_gram (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) (i j : Preparation) :
    ⟪evolve p f i, evolve p f j⟫_ℂ = timeKernel p i j := by
  rcases i with _|⟨a,s⟩ <;> rcases j with _|⟨b,t⟩ <;>
    simp only [evolve, inner_smul_left, inner_smul_right, e, gramValue, timeKernel, mul_zero]
  exact mul_left_comm _ _ _

theorem invariant (p : ℕ) (u : ℝ) (i j : Preparation) :
    timeKernel p (advance u i) (advance u j) = timeKernel p i j := by
  rcases i with _|⟨a,s⟩ <;> rcases j with _|⟨b,t⟩
  · rfl
  · rfl
  · rfl
  simp only [advance, Option.map_some, timeKernel, drift_add, kernel_shift, phase_sum, mul_pow,
    map_mul]
  have h : conj (phase u ^ (p+2)) * phase u ^ (p+2) = 1 := by
    rw [map_pow, ← mul_pow, phase_pair, one_pow]
  rw [mul_mul_mul_comm, ← mul_assoc (conj (phase u ^ (p+2))) (phase u ^ (p+2)), h, one_mul,
    mul_left_comm]

theorem regular (p : ℕ) (i j : Preparation) : Continuous (fun u => timeKernel p i (advance u j)) := by
  rcases i with _|⟨a,s⟩ <;> rcases j with _|⟨b,t⟩
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  exact continuous_const.mul (((phase_cont.comp (continuous_id'.add continuous_const)).pow _).mul
    (((kernel_cont (drift a s) t).comp (continuous_id'.add continuous_const)).pow _))

theorem stationary (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) :
    Stationary translations (evolve p f) := by
  constructor
  · intro u i j
    rw [evolve_gram e, evolve_gram e]
    exact invariant _ _ _ _
  · intro i j
    simp_rw [evolve_gram e]
    exact regular _ _ _

def inside (p : ℕ) := evolve p (interior p)
def outside (p : ℕ) := evolve p (boundary p)

theorem inside_stationary (p : ℕ) : Stationary translations (inside p) :=
  stationary (interior_gram p)

theorem outside_stationary (p : ℕ) : Stationary translations (outside p) :=
  stationary (boundary_gram p)

theorem timed_match (p : ℕ) (i j : Preparation) :
    ⟪inside p i,inside p j⟫_ℂ = ⟪outside p i,outside p j⟫_ℂ :=
  (evolve_gram (interior_gram p) i j).trans (evolve_gram (boundary_gram p) i j).symm

end
end Theory.Cylinder
