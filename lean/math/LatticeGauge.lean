import math.GraphFlux
import math.ModeCurrents

/-!
# Electric flux and charged fields on a graph

In the Fourier basis of the compact circle, an edge carries integer
electric flux. Multiplication by a link phase raises that flux by one.
We work on all coefficient families, where every formula is pointwise
finite. No Hilbert space completion or continuum limit is asserted.
-/

namespace Theory.LatticeGauge
noncomputable section
open OneParticle QuantumField

abbrev State (E W : Type*) := (E → ℤ) → W
variable {V E W : Type*} [DecidableEq V] [AddCommGroup W] [Module ℂ W]

/-- Change the flux by `b` and apply a matter operator to the old coefficient. -/
def dress (b : E → ℤ) (X : Module.End ℂ W) : Module.End ℂ (State E W) where
  toFun ψ a := X (ψ (a-b))
  map_add' ψ χ := by ext; simp
  map_smul' z ψ := by ext; simp

@[simp] theorem dress_apply (b : E → ℤ) (X : Module.End ℂ W) (ψ : State E W) (a : E → ℤ) :
    dress b X ψ a = X (ψ (a-b)) := rfl

theorem dress_mul (b c : E → ℤ) (X Y : Module.End ℂ W) :
    dress b X * dress c Y = dress (b + c) (X * Y) := by
  ext ψ a
  simp [Module.End.mul_apply, sub_sub]

@[simp] theorem dress_one : dress (0 : E → ℤ) (1 : Module.End ℂ W) = 1 := by
  ext ψ a
  simp

/-- Diagonal functions include electric energy and flux through a cut. -/
def diag (f : (E → ℤ) → ℂ) : Module.End ℂ (State E W) where
  toFun ψ a := f a • ψ a
  map_add' ψ χ := by ext; simp [smul_add]
  map_smul' z ψ := by ext; simp [smul_comm (f _) z]

@[simp] theorem diag_apply (f : (E → ℤ) → ℂ) (ψ : State E W) (a : E → ℤ) :
    diag f ψ a = f a • ψ a := rfl

theorem diag_commute (f g : (E → ℤ) → ℂ) :
    Commute (diag f : Module.End ℂ (State E W)) (diag g) := by
  show _ * _ = _ * _
  ext ψ a
  simp only [Module.End.mul_apply, diag_apply]
  exact smul_comm _ _ _

/-- A discrete derivative replaces the commutator with an electric observable. -/
theorem diag_bracket (f : (E → ℤ) → ℂ) (b : E → ℤ) (X : Module.End ℂ W) :
    diag f * dress b X - dress b X * diag f =
      diag (fun a => f a - f (a-b)) * dress b X := by
  ext ψ a
  simp [Module.End.mul_apply, map_smul, sub_smul]

variable (D : Modes V W)

def density (x : V) : Module.End ℂ (State E W) := dress 0 (D.move x x)

def line (i j : V) (b : E → ℤ) := dress b (D.move i j)

/-- Net matter charge delivered to a site by moving from j to i. -/
def change (x i j : V) : ℤ := (if x = i then 1 else 0) - (if x = j then 1 else 0)

theorem density_bracket (h : D.CurrentLaw) (x i j : V) (b : E → ℤ) :
    density D x * line D i j b - line D i j b * density D x =
      (change x i j : ℂ) • line D i j b := by
  unfold density line
  rw [dress_mul, dress_mul, zero_add, add_zero]
  ext ψ a
  have eq := congrArg (fun T : Module.End ℂ W => T (ψ (a-b))) (h.moves x x i j)
  simp only [LinearMap.sub_apply, dress_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, change]
  simp only [LinearMap.sub_apply] at eq
  rw [eq]
  split_ifs with hi hj <;> subst_vars <;> simp

variable [Fintype E] (G : FluxGraph V E)

def flux (x : V) : Module.End ℂ (State E W) := diag fun a => ((G.boundary a x : ℤ) : ℂ)

def gauss (x : V) : Module.End ℂ (State E W) := flux G x - density D x

theorem flux_bracket (x : V) (b : E → ℤ) (X : Module.End ℂ W) :
    flux G x * dress b X - dress b X * flux G x =
      ((G.boundary b x : ℤ) : ℂ) • dress b X := by
  rw [flux, diag_bracket]
  ext ψ a
  simp [Module.End.mul_apply, G.boundary_sub]

/-- The endpoint defect is exactly the failure of gauge invariance. -/
theorem gauss_bracket (h : D.CurrentLaw) (x i j : V) (b : E → ℤ) :
    gauss D G x * line D i j b - line D i j b * gauss D G x =
      (((G.boundary b x : ℤ) : ℂ) - change x i j) • line D i j b := by
  rw [sub_smul ((G.boundary b x : ℤ) : ℂ) (change x i j : ℂ) (line D i j b),
    ← density_bracket D h]
  unfold line
  rw [← flux_bracket]
  unfold gauss
  rw [sub_mul, mul_sub]
  abel

/-- Any path with the given boundary dresses the charged endpoints.
A closed flux string needs no change in matter charge. -/
theorem line_invariant (h : D.CurrentLaw) (i j : V) (b : E → ℤ)
    (hb : ∀ x, G.boundary b x = change x i j) (x : V) :
    Commute (gauss D G x) (line D i j b) :=
  sub_eq_zero.mp (by rw [gauss_bracket D G h, hb, sub_self, zero_smul])

theorem link_invariant [DecidableEq E] (h : D.CurrentLaw) (e : E) (x : V) :
    Commute (gauss D G x) (line D (G.dst e) (G.src e) (Pi.single e 1)) :=
  line_invariant D G h _ _ _ (G.boundary_single e 1) x

end
end Theory.LatticeGauge
