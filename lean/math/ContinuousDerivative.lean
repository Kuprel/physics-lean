import math.ContinuousRadius

/-!
# The common invariant domain and the actual differentiated action
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

open SchrodingerMath

theorem path_product (a b c t : ℝ) :
    path a b c t = move (a*t) (b*t) 0 * move 0 0 (c*t) := by
  apply LightPlane.ext
  · simp [path,entry_move]
  · simp [path,on_move,offset_mul]

theorem path_zero (a b c : ℝ) : path a b c 0 = 1 := by
  apply LightPlane.ext <;> simp [path,entry_move,on_move]

theorem along_mode (r : ℝ) (s : Bool) (a b c t : ℝ) (k : ℤ) :
    D r s (path a b c t) (LightModes.wave k) =
      Multiplier.phase (c*weight s k) t •
        D r s (move (a*t) (b*t) 0) (LightModes.wave k) := by
  rw [path_product,map_mul,Module.End.mul_apply,rotation,map_smul]
  congr 1
  unfold Multiplier.phase
  rw [show c*t*weight s k = t*(c*weight s k) by ring]

def responseMode (r : ℝ) (s : Bool) (a b c : ℝ) (k : ℤ) : core :=
  up r a b • basis (k+1) + downCoeff r a b • basis (k-1) + ((c*weight s k:ℝ):ℂ) • basis k

def Rate (r : ℝ) (s : Bool) (a b c : ℝ) (x y : Fiber) :=
  HasDerivAt (fun t => D r s (path a b c t) x) (-I • y) 0

theorem mode_rate (r : ℝ) (s : Bool) (a b c : ℝ) (k : ℤ) :
    Rate r s a b c (LightModes.wave k) (responseMode r s a b c k) := by
  unfold Rate
  simp_rw [along_mode]
  refine ((Multiplier.phase_rate (c*weight s k) 0).fun_smul
    (strong_translation r s a b (LightModes.wave k))).congr_deriv ?_
  have z : move (a*0) (b*0) 0 = 1 := by simpa [path] using path_zero a b 0
  rw [z,map_one,Module.End.one_apply,translate_wave]
  simp only [Multiplier.phase,zero_mul,neg_zero,Complex.ofReal_zero,Complex.exp_zero,
    one_smul,mul_one,responseMode,Submodule.coe_add,Submodule.coe_smul_of_tower]
  change _ = -I • (up r a b • LightModes.wave (k+1) + downCoeff r a b • LightModes.wave (k-1)
    + ((c*weight s k:ℝ):ℂ) • LightModes.wave k)
  module

variable {r a b c : ℝ} {s : Bool} {x y : Fiber}

theorem Rate.unique {z : Fiber} (h : Rate r s a b c x y) (g : Rate r s a b c x z) :
    y = z := smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) (HasDerivAt.unique h g)

theorem Rate.add {u w : Fiber} (h : Rate r s a b c x y) (g : Rate r s a b c u w) :
    Rate r s a b c (x+u) (y+w) := by
  unfold Rate at *
  simpa only [map_add,smul_add] using h.fun_add g

theorem Rate.scale (h : Rate r s a b c x y) (d : ℂ) :
    Rate r s a b c (d • x) (d • y) := by
  unfold Rate at *
  simp_rw [map_smul]
  exact (h.const_smul d).congr_deriv (smul_comm _ _ _)

theorem exists_rate (r : ℝ) (s : Bool) (a b c : ℝ) (x : core) :
    ∃ y : core, Rate r s a b c x y := by
  obtain ⟨x,hx⟩ := x
  change x ∈ Submodule.span ℂ (Set.range LightModes.wave) at hx
  change ∃ y : core, Rate r s a b c x y
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    exact ⟨_,mode_rate r s a b c k⟩
  | zero =>
    refine ⟨0,?_⟩
    simpa [Rate] using (hasDerivAt_const (0:ℝ) (0:Fiber))
  | add x y _ _ u v =>
    obtain ⟨f,hf⟩ := u
    obtain ⟨g,hg⟩ := v
    exact ⟨f+g,hf.add hg⟩
  | smul d x _ u =>
    obtain ⟨f,hf⟩ := u
    exact ⟨d • f,hf.scale d⟩

def generator (r : ℝ) (s : Bool) (a b c : ℝ) : Module.End ℂ core where
  toFun x := (exists_rate r s a b c x).choose
  map_add' x y := Subtype.ext ((exists_rate r s a b c (x+y)).choose_spec.unique
    ((exists_rate r s a b c x).choose_spec.add (exists_rate r s a b c y).choose_spec))
  map_smul' d x := Subtype.ext ((exists_rate r s a b c (d • x)).choose_spec.unique
    ((exists_rate r s a b c x).choose_spec.scale d))

theorem generator_rate (r : ℝ) (s : Bool) (a b c : ℝ) (x : core) :
    Rate r s a b c x (generator r s a b c x) :=
  (exists_rate r s a b c x).choose_spec

theorem generator_mode (r : ℝ) (s : Bool) (a b c : ℝ) (k : ℤ) :
    generator r s a b c (basis k) = responseMode r s a b c k :=
  Subtype.ext ((generator_rate _ _ _ _ _ _).unique (mode_rate r s a b c k))


end
end Theory.ContinuousGenerators
