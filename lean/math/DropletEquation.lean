import math.DropletIntegral

/-!
# A solution of the scalar droplet equation

The equation is Δₓu + ∂²ᵧu − (1/y)∂ᵧu = 0. Each of the directional
derivatives used here must exist. For real data the customary scalar
z = 1/2 − u obeys the same equation.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Profile (E : Type*) := ℝ → ℝ → ℝ → E

def dx (u : Profile E) (a b y : ℝ) := deriv (fun x => u x b y) a
def db (u : Profile E) (a b y : ℝ) := deriv (fun x => u a x y) b
def dy (u : Profile E) (a b y : ℝ) := deriv (u a b) y

structure Solves (u : Profile E) : Prop where
  x : ∀ a b y, 0 < y → DifferentiableAt ℝ (fun t => u t b y) a
  b : ∀ a b y, 0 < y → DifferentiableAt ℝ (fun t => u a t y) b
  y : ∀ a b y, 0 < y → DifferentiableAt ℝ (u a b) y
  xx : ∀ a b y, 0 < y → DifferentiableAt ℝ (fun t => dx u t b y) a
  bb : ∀ a b y, 0 < y → DifferentiableAt ℝ (fun t => db u a t y) b
  yy : ∀ a b y, 0 < y → DifferentiableAt ℝ (dy u a b) y
  equation : ∀ a b y, 0 < y →
    dx (dx u) a b y + db (db u) a b y + dy (dy u) a b y - y⁻¹ • dy u a b y = 0

def surface (f : ℂ → E) (a b y : ℝ) := extend f ⟨a,b⟩ y

theorem surface_eq (f : ℂ → E) : surface f = integrate base f := by
  funext a b y
  exact (at_point f ⟨a,b⟩ y).symm

variable {f : ℂ → E} (hf : Integrable f)
include hf

theorem rate_x (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => surface f t b y) (integrate side f a b y) a := by
  rw [surface_eq]
  refine parameter hf control_base control_side id (fun _ => b) (fun _ => y) hy
    continuousAt_const ?_
  intro t _ z
  simpa only [one_smul] using! (side_rate (t-z.re) (b-z.im) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.re)

theorem rate_b (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => surface f a t y) (integrate (swap side) f a b y) b := by
  rw [surface_eq]
  refine parameter hf control_base control_side.swap (fun _ => a) id (fun _ => y) hy
    continuousAt_const ?_
  intro t _ z
  simp only [entry, id_eq, swap]
  simp_rw [base_flip (a-z.re)]
  simpa only [one_smul] using! (side_rate (t-z.im) (a-z.re) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.im)

theorem rate_y (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (surface f a b) (integrate height f a b y) y := by
  rw [surface_eq]
  exact parameter hf control_base control_height (fun _ => a) (fun _ => b) id hy
    continuousAt_id (fun t ht z => height_rate _ _ ht)

theorem rate_xx (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => dx (surface f) t b y) (integrate side2 f a b y) a := by
  simp only [dx, (rate_x hf _ b y hy).deriv]
  refine parameter hf control_side control_side2 id (fun _ => b) (fun _ => y) hy
    continuousAt_const ?_
  intro t _ z
  simpa only [one_smul] using! (side2_rate (t-z.re) (b-z.im) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.re)

theorem rate_bb (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => db (surface f) a t y) (integrate (swap side2) f a b y) b := by
  simp only [db, (rate_b hf a _ y hy).deriv]
  refine parameter hf control_side.swap control_side2.swap (fun _ => a) id (fun _ => y) hy
    continuousAt_const ?_
  intro t _ z
  simpa only [one_smul] using! (side2_rate (t-z.im) (a-z.re) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.im)

theorem rate_yy (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (dy (surface f) a b) (integrate height2 f a b y) y := by
  have g := parameter hf control_height control_height2 (fun _ => a) (fun _ => b) id hy
    continuousAt_id (fun t ht z => height2_rate _ _ ht)
  apply g.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with t ht
  exact (rate_y hf a b t ht).deriv

theorem solves : Solves (surface f) := by
  refine ⟨fun a b y h => (rate_x hf a b y h).differentiableAt,
    fun a b y h => (rate_b hf a b y h).differentiableAt,
    fun a b y h => (rate_y hf a b y h).differentiableAt,
    fun a b y h => (rate_xx hf a b y h).differentiableAt,
    fun a b y h => (rate_bb hf a b y h).differentiableAt,
    fun a b y h => (rate_yy hf a b y h).differentiableAt, ?_⟩
  intro a b y hy
  rw [dx, db, dy, dy, (rate_xx hf a b y hy).deriv, (rate_bb hf a b y hy).deriv,
    (rate_yy hf a b y hy).deriv, (rate_y hf a b y hy).deriv]
  have ha := control_side2.integrable hf a b hy
  have hb := control_side2.swap.integrable hf a b hy
  have hc := control_height2.integrable hf a b hy
  have hd := (control_height.integrable hf a b hy).smul y⁻¹
  have g := integral_add (ha.add hb) hc
  have k := integral_sub ((ha.add hb).add hc) hd
  simp only [Pi.add_apply, Pi.smul_apply] at g k
  simp only [integrate]
  rw [smul_comm y⁻¹, ← smul_add, ← smul_add, ← smul_sub, ← integral_smul,
    ← integral_add ha hb, ← g, ← k]
  simp only [entry, swap, ← add_smul, smul_smul, ← sub_smul, kernel_equation _ _ hy,
    zero_smul, integral_zero, smul_zero]

end
end Theory.Droplet
