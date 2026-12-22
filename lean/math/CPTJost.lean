import math.CPTLocality
import math.CPTAnalytic
import math.TimeBlocks

/-! # Jost configurations and the analytic CPT identity -/
namespace Theory.CPT
open Complex Set Filter Topology
open scoped Real
noncomputable section

variable {n : ℕ} {A : Type*}

/-- A real open set whose successive differences are in one spacelike
wedge. The same holds for their positive linear combinations. -/
def patch (n : ℕ) := {x : RealPoints n |
  ∀ i j : Fin n, i < j → |x j 0 - x i 0| < x j 3 - x i 3}

theorem patch_open : IsOpen (patch n) := by
  simp only [patch,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

def base (n : ℕ) : RealPoints n := fun i => ![0,0,0,(i.val:ℝ)]
theorem base_mem : base n ∈ patch n := by
  intro i j hij
  simpa [base] using (show (i.val:ℝ) < j.val by exact_mod_cast hij)

def turn (u : ℂ) (x : Z) : Z :=
  ![cosh (2*u)*x 0+sinh (2*u)*x 3,-x 1,-x 2,sinh (2*u)*x 0+cosh (2*u)*x 3]

def orbit (x : RealPoints n) (u : ℂ) : Points n := fun i => turn u (embed x i)

theorem orbit_entire (x : RealPoints n) : Differentiable ℂ (orbit x) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [orbit,turn] <;> fun_prop

def invert (z : Points n) : Points n := fun i => -z i.rev
def rev {B : Type*} (a : Fin n → B) := fun i : Fin n => a i.rev

theorem rev_list {B : Type*} (a : Fin n → B) :
    List.ofFn (rev a) = (List.ofFn a).reverse := by
  exact TimeBlocks.reverse_list a

theorem invert_entire : AnalyticOnNhd ℂ (invert (n := n)) univ := by
  let L : Points n →L[ℂ] Points n := LinearMap.toContinuousLinearMap
    { toFun := invert
      map_add' := by intro z w; ext; simp [invert,add_comm]
      map_smul' := by intro a z; ext; simp [invert] }
  exact L.analyticOnNhd _

abbrev Kernel (A : Type*) := List (A × Z) → ℂ
def W (K : Kernel A) (a : Fin n → A) (z : Points n) :=
  K (List.ofFn fun i => (a i,z i))

def realValue (K : Kernel A) (w : List (A × Point)) :=
  K (w.map (fun p => (p.1,fun j => (p.2 j : ℂ))))

def slots (a : Fin n → A) (x : RealPoints n) :=
  List.ofFn fun i => (a i,x i)

theorem eval_slots (K : Kernel A) (a : Fin n → A) (x : RealPoints n) :
    realValue K (slots a x) = W K a (embed x) := by
  rw [realValue,slots,List.map_ofFn]
  rfl

theorem eval_rev (K : Kernel A) (a : Fin n → A) (x : RealPoints n) :
    realValue K (slots a (-x)).reverse = W K (rev a) (invert (embed x)) := by
  rw [slots,← rev_list,realValue,List.map_ofFn]
  simp [W,invert,rev,Function.comp_def]
  rfl

def action (s : A → Spin) (a : Fin n → A) (u : ℂ) :=
  product (fun b => (s b).weight u) (List.ofFn a)

theorem action_entire (s : A → Spin) (a : Fin n → A) :
    Differentiable ℂ (action s a) := by
  have h (w : List A) : Differentiable ℂ (fun u => product (fun b => (s b).weight u) w) := by
    induction w with
    | nil => simp
    | cons b w ih => exact (s b).analytic.mul ih
  exact h _

/-- The connected extended tube, a real Lorentz covariance law and
adjacent local exchanges at spacelike points. Only the boost and rotation
in turn are needed. A separate boundary limit will supply the distributions. -/
structure Continuation (s : A → Spin) (K : Kernel A) where
  U : ∀ n : ℕ, Set (Points n)
  opened : ∀ n, IsOpen (U n)
  connected : ∀ n, IsPreconnected (U n)
  real_patch : ∀ {n} {x : RealPoints n}, x ∈ patch n → embed x ∈ U n
  paths : ∀ {n} {x : RealPoints n}, x ∈ patch n → ∀ u, orbit x u ∈ U n
  identityDomain : ∀ n, MapsTo invert (U n) (U n)
  analytic : ∀ {n} (a : Fin n → A), AnalyticOnNhd ℂ (W K a) (U n)
  covariance : ∀ {n} (a : Fin n → A) {x : RealPoints n}, x ∈ patch n → ∀ t : ℝ,
    W K a (orbit x t) = action s a t * W K a (embed x)
  locality : ∀ {n} (a : Fin n → A) {x : RealPoints n}, x ∈ patch n →
    LocalOn (fun p : A × Point => s p.1) (realValue K) (slots a (-x))

end
end Theory.CPT
