import math.EventFullReadout
import math.EventDrift

/-!
# A single transfer determines force, rotation and elapsed time

The hypotheses on a measured transfer are invertibility of the
position response to initial velocity and a linear kernel test.
Solving the commutator equation finds the skew generator. Inverting
the position response then gives the initial tidal matrix.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator

variable {m : ℕ}

def Rigid (B : Screen m) := ∀ Z : Screen m, Zᵀ = -Z → B * Z = Z * B → Z = 0

def Good (p : Record m) := IsUnit p.1.B ∧ Rigid p.1.B

def Solves (p : Record m) (Ω : Screen m) :=
  Ωᵀ = -Ω ∧ p.2.B - p.1.A = p.1.B * Ω - Ω * p.1.B

variable {p : Record m} {Ω Ξ : Screen m}

theorem Good.unique (g : Good p) (a : Solves p Ω) (b : Solves p Ξ) : Ω = Ξ := by
  apply sub_eq_zero.mp
  apply g.2
  · rw [transpose_sub,a.1,b.1]; abel
  · rw [mul_sub,sub_mul]
    apply sub_eq_zero.mp
    rw [show p.1.B*Ω - p.1.B*Ξ - (Ω*p.1.B - Ξ*p.1.B) =
      (p.1.B*Ω - Ω*p.1.B) - (p.1.B*Ξ - Ξ*p.1.B) from by abel]
    exact sub_eq_zero.mpr (a.2.symm.trans b.2)

def spin (p : Record m) : Screen m := by
  classical
  exact if h : ∃ W, Solves p W then h.choose else 0

theorem Good.spin_eq (g : Good p) (a : Solves p Ω) : spin p = Ω := by
  have e : ∃ W, Solves p W := ⟨_,a⟩
  rw [spin,dite_eq_left e]
  exact g.unique e.choose_spec a

def initialForce (p : Record m) :=
  p.1.B⁻¹ * (p.1.A * spin p - spin p * p.1.A - p.2.A)

def output (p : Record m) (X Y : Screen m) := p.1.A * X + p.1.B * Y

def Shows (p : Record m) (t : ℝ) :=
  ∃ X Y P Q, Drift (initialForce p) (spin p) X Y P Q ∧
    (output p P Q)ᵀ * output p X Y - Pᵀ * X = t • (Pᵀ * P)

def clock (p : Record m) : ℝ := by
  classical
  exact if h : ∃ t, Shows p t then h.choose else 0

variable [NeZero m] {F : Tidal m} {t : ℝ}

theorem good_iff : Good (sample F t) ↔ IsUnit (B F t) ∧ Rigid (B F t) := by
  simp only [Good,sample_eq,B_encode]

theorem solution (h : Rotating F Ω) (s : Ωᵀ = -Ω) :
    Solves (sample F t) Ω := by
  simp only [Solves,sample_eq,A_encode,B_encode]
  exact ⟨s,(h.constraints t).1⟩

theorem recover (h : Rotating F Ω) (s : Ωᵀ = -Ω) (g : Good (sample F t)) :
    spin (sample F t) = Ω ∧ initialForce (sample F t) = F.K 0 := by
  have e := g.spin_eq (solution h s)
  refine ⟨e,?_⟩
  rw [initialForce,e]
  simp only [sample_eq,A_encode,B_encode]
  rw [(h.constraints t).2,sub_sub_cancel,Matrix.nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).mp (good_iff.mp g).1)]

theorem output_eq (X Y : Screen m) :
    output (sample F t) X Y = path F X Y t := by
  simp [output,sample_eq,path]

def HasDrift (K Ω : Screen m) := ∃ X Y P Q, Drift K Ω X Y P Q

theorem shows_iff (h : Rotating F Ω) (s : Ωᵀ = -Ω) (g : Good (sample F t))
    (a : HasDrift (F.K 0) Ω) (u : ℝ) : Shows (sample F t) u ↔ u = t := by
  obtain ⟨o,k⟩ := recover h s g
  simp only [Shows,o,k,output_eq]
  constructor
  · rintro ⟨X,Y,P,Q,d,e⟩
    exact d.injective (e.symm.trans (h.elapsed s d t))
  · rintro rfl
    obtain ⟨X,Y,P,Q,d⟩ := a
    exact ⟨X,Y,P,Q,d,h.elapsed s d _⟩

theorem read_time (h : Rotating F Ω) (s : Ωᵀ = -Ω) (g : Good (sample F t))
    (a : HasDrift (F.K 0) Ω) : clock (sample F t) = t := by
  have e : ∃ u, Shows (sample F t) u := ⟨t,(shows_iff h s g a t).mpr rfl⟩
  rw [clock,dite_eq_left e]
  exact (shows_iff h s g a _).mp e.choose_spec

end
end Theory.JacobiEvolution.Coupled.Full
