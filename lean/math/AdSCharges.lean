import math.Virasoro
import math.AdSConstantStress
import math.BrownYork

/-!
# Brown–Henneaux charges of global cylinder data

Use the chiral waves P ± Q of the metric and the renormalized Brown–York
normalization. The Hamiltonian input is the action of a boundary generator
by the corresponding infinitesimal diffeomorphism. Its geometric action on
the two waves is the coadjoint variation of AdSSymmetry.chiral_variation.
-/
namespace Theory.CylinderModes
noncomputable section
open Real AdSCylinder Holography
open Complex (I)
open scoped Topology ContDiff BoundedContinuousFunction

variable {L G : ℝ} {W X : ℝ → ℂ}

def field (h : Regular W) : ℝ →ᵇ ℂ :=
  ⟨⟨W,h.smooth.continuous⟩, Metric.isBounded_range_iff.mp
    (h.repeats.isBounded_of_continuous (by positivity) h.smooth.continuous)⟩

theorem regular_mode (n : ℤ) : Regular (mode n) :=
  ⟨by
    have hc : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    unfold mode
    exact (contDiff_const.mul hc).cexp, periodic n⟩

theorem regular_deriv (h : Regular W) : Regular (deriv W) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,fun x => ?_⟩
  rw [← deriv_comp_add_const, funext h.repeats]

theorem regular_ward (c : ℝ) (h : Regular W) (f : Regular X) : Regular (ward c X W) := by
  have a := regular_deriv h
  have b := regular_deriv f
  have d := regular_deriv (regular_deriv b)
  constructor
  · have := h.smooth
    have hx := f.smooth
    have ha := a.smooth
    have hb := b.smooth
    have hd := d.smooth
    unfold ward
    fun_prop
  · intro x
    simp only [ward,h.repeats x,f.repeats x,a.repeats x,b.repeats x,d.repeats x]

/-- Boolean labels distinguish the independent left and right sectors. -/
def wave (hL : L ≠ 0) (s : Global L) (b : Bool) (x : ℝ) : ℂ :=
  let F := (correspondenceOnCylinder hL s).val
  if b then F.1.val x else F.2.val x

theorem regular_wave (hL : L ≠ 0) (s : Global L) (b : Bool) : Regular (wave hL s b) := by
  let F := correspondenceOnCylinder hL s
  cases b
  · change Regular (fun x => (F.val.2.val x : ℂ))
    exact ⟨Complex.ofRealCLM.contDiff.comp F.val.2.property,
      fun x => congrArg Complex.ofReal (F.property.2 x)⟩
  · change Regular (fun x => (F.val.1.val x : ℂ))
    exact ⟨Complex.ofRealCLM.contDiff.comp F.val.1.property,
      fun x => congrArg Complex.ofReal (F.property.1 x)⟩

def normalize (L G : ℝ) (W : ℝ → ℂ) (x : ℝ) := ((L/(4*G):ℝ):ℂ)*W x

theorem regular_scale (L G : ℝ) (h : Regular W) : Regular (normalize L G W) :=
  ⟨contDiff_const.mul h.smooth,fun x => by rw [normalize,normalize,h.repeats]⟩

def generator (j : Bool) (n : ℤ) (b : Bool) : ℝ → ℂ := if b = j then mode n else 0

theorem regular_generator (j : Bool) (n : ℤ) (b : Bool) : Regular (generator j n b) := by
  unfold generator
  split
  · exact regular_mode n
  · exact ⟨contDiff_const,fun _ => rfl⟩

def geometric (X W : ℝ → ℂ) (x : ℝ) :=
  X x * deriv W x + 2 * deriv X x * W x - deriv (deriv (deriv X)) x / 2

theorem normalized (L G : ℝ) (X W : ℝ → ℂ) :
    normalize L G (geometric X W) =
      ward (brownHenneaux L G) X (normalize L G W) := by
  funext x
  rw [ward,normalize,geometric]
  unfold normalize brownHenneaux
  rw [deriv_const_mul_field]
  push_cast
  ring

variable (hL : L ≠ 0) (G : ℝ) (s : Global L)

def state (i : Bool) := normalize L G (wave hL s i)
def Q (i : Bool) (m : ℤ) := charge m (state hL G s i)

theorem smooth_state (i : Bool) : Regular (state hL G s i) :=
  regular_scale L G (regular_wave hL s i)

def tangent (i j : Bool) (n : ℤ) :=
  normalize L G (geometric (generator j n i) (wave hL s i))

theorem smooth_tangent (i j : Bool) (n : ℤ) : Regular (tangent hL G s i j n) := by
  rw [tangent,normalized]
  exact regular_ward _ (smooth_state hL G s i) (regular_generator j n i)

/-- Differentiate the charge in the direction of the boundary diffeomorphism. -/
def poisson (i j : Bool) (m n : ℤ) :=
  fderiv ℂ (fun T : ℝ →ᵇ ℂ => charge m T) (field (smooth_state hL G s i))
    (field (smooth_tangent hL G s i j n))

theorem action (i j : Bool) (m n : ℤ) :
    poisson hL G s i j m n =
      charge m (ward (brownHenneaux L G) (generator j n i) (state hL G s i)) := by
  rw [poisson,(integrable m _).fderiv]
  change charge m (tangent hL G s i j n) = _
  rw [tangent,normalized]
  rfl

theorem commuting {i j : Bool} (h : i ≠ j) (m n : ℤ) : poisson hL G s i j m n = 0 := by
  rw [action,generator,ite_eq_right h]
  simp [ward,charge,avg]

theorem brown_henneaux (i : Bool) (m n : ℤ) :
    I * poisson hL G s i i m n =
      ((m:ℂ)-n) * Q hL G s i (m+n) + central (3*L/(2*G)) m n := by
  rw [action,generator,ite_eq_left rfl]
  exact virasoro (brownHenneaux L G) (smooth_state hL G s i) m n

open BTZQuotient (left right)

def vacuum (hL : L ≠ 0) (G : ℝ) :=
  constantSolution hL (left L G (BTZ.thermalAdS G) 0) (right L G (BTZ.thermalAdS G) 0)

theorem vacuum_modes {G : ℝ} (hl : 0 < L) (hg : 0 < G) (i : Bool) (m : ℤ) :
    Q hl.ne' G (vacuum hl.ne' G) i m = -((brownHenneaux L G:ℝ):ℂ)/24 * kr m := by
  have h := global_charges (M := BTZ.thermalAdS G) (J := 0) hl hg 0 1 0
    ((AdSVacuumEnergy.charges hl hg 0 1 0 _ _).mpr ⟨rfl,rfl⟩)
  have a : state hl.ne' G (vacuum hl.ne' G) i =
      fun _ => -((brownHenneaux L G:ℝ):ℂ)/24 := by
    funext x
    simp only [state,normalize,wave,vacuum,constantSolution,Equiv.apply_symm_apply,
      constantData,h.1,h.2,ite_self,brownHenneaux]
    push_cast
    ring
  rw [Q,a,constant]

end
end Theory.CylinderModes
