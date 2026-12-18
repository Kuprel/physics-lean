import math.LittleGenerators
import math.Helicity

/-!
# The two invariants on the entire positive-energy orbit

The Wigner construction uses the opposite overall metric sign. Its
boosts can be made proper by a reflection fixing the reference vector.
-/
namespace Theory.PauliLubanski
open Complex
noncomputable section

open Matrix

theorem opposite : metric = -Gauge.metric := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric,sign,Gauge.metric]

theorem of_wigner {L : Mat} (h : Wigner.IsFrame L) (hd : L.det = 1) : Frame L := by
  refine ⟨?_,hd⟩
  rw [opposite,Matrix.mul_neg,Matrix.neg_mul,h.eq]

theorem proper_frame {k p : Four} (hk : Helicity.mirror *ᵥ k = k) {L : Mat}
    (h : Wigner.IsFrame L) (hp : L *ᵥ k = p) : ∃ F : Mat, Frame F ∧ F *ᵥ k = p := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.abs_det with hd | hd
  · exact ⟨L,of_wigner h hd,hp⟩
  exact ⟨L * Helicity.mirror,of_wigner (h.mul Helicity.mirror_isFrame)
    (by rw [det_mul,hd,Helicity.det_mirror,neg_one_mul,neg_neg]),
    by rw [← mulVec_mulVec,hk,hp]⟩

theorem massive_frames {m : ℝ} (hm : 0 < m) (p : Wigner.Shell m) :
    ∃ F : Mat, Frame F ∧ F *ᵥ rest m = p.momentum := by
  apply proper_frame _ (Wigner.boost_isFrame hm p.on_shell p.energy_pos)
    (Wigner.boost_rest hm.ne' p.momentum)
  funext i
  fin_cases i <;> simp [Helicity.mirror,mulVec_diagonal]

theorem null_frames (p : Wigner.Shell 0) :
    ∃ F : Mat, Frame F ∧ F *ᵥ ray = p.momentum :=
  proper_frame Helicity.mirror_fixes_momentum
    (Helicity.nullBoost_isFrame p.momentum p.energy_pos)
    (Helicity.nullBoost_q (by simpa using p.on_shell) p.energy_pos)

/-- A choice of proper standard frames over the orbit. -/
structure Section (m : ℝ) (k : Four) where
  frame : Wigner.Shell m → Mat
  proper : ∀ p, Frame (frame p)
  carries : ∀ p, frame p *ᵥ k = p.momentum

theorem has_massive_section {m : ℝ} (hm : 0 < m) : Nonempty (Section m (rest m)) := by
  choose F hF hx using massive_frames hm
  exact ⟨⟨F,hF,hx⟩⟩

theorem has_null_section : Nonempty (Section 0 ray) := by
  choose F hF hx using null_frames
  exact ⟨⟨F,hF,hx⟩⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  {m s : ℝ} {k : Four} {D : Differential (Module.End ℂ V)}

def W (σ : Section m k) (D : Differential (Module.End ℂ V)) (i : Fin 4)
    (ψ : Wigner.Shell m → V) (p : Wigner.Shell m) : V :=
  component (response p.momentum (σ.frame p) D) i (ψ p)

def Wsq (σ : Section m k) (D : Differential (Module.End ℂ V)) (ψ : Wigner.Shell m → V) :=
  W σ D 0 (W σ D 0 ψ) - W σ D 1 (W σ D 1 ψ) -
    W σ D 2 (W σ D 2 ψ) - W σ D 3 (W σ D 3 ψ)

theorem Wsq_eq (σ : Section m k) (ψ : Wigner.Shell m → V) (p : Wigner.Shell m) :
    Wsq σ D ψ p = square (response p.momentum (σ.frame p) D) (ψ p) := by
  rw [square_eq]
  rfl

theorem massive_orbit (h : MassiveSpin m s D) (σ : Section m (rest m))
    (ψ : Wigner.Shell m → V) :
    Wsq σ D ψ = (-(m^2)*s*(s+1)) • ψ := by
  funext p
  rw [Wsq_eq,← σ.carries p,massive h (σ.proper p)]
  rfl

def P (i : Fin 4) (ψ : Wigner.Shell m → V) (p : Wigner.Shell m) := p.momentum i • ψ p

theorem helicity_orbit (h : Represents ray D) {j : ℝ} (he : D Jz = (j:ℂ) • 1)
    (σ : Section 0 ray) (i : Fin 4) (ψ : Wigner.Shell 0 → V) :
    W σ D i ψ = (j:ℂ) • P i ψ := by
  funext p
  have eq := helicity h he (σ.proper p) i
  rw [σ.carries p] at eq
  rw [W,eq,Pi.smul_apply,P,LinearMap.smul_apply,LinearMap.smul_apply,Module.End.one_apply,
    smul_comm]

end
end Theory.PauliLubanski
