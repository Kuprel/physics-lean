import FromAxioms.WeakDoublet

/-!
# Masses and the neutral rotation from one Higgs doublet

In a local inertial frame take the vacuum (0,v/√2) of hypercharge
one half. The gauge fields have canonically normalized kinetic terms.
Expand the squared length of the covariant derivative on that vacuum,
one spacetime component at a time.
-/
namespace FromAxioms.GaugeMasses
noncomputable section
open Matrix WeakDoublet

def neutral (g g' : ℝ) := Real.sqrt (g^2 + g'^2)
def mW (g v : ℝ) := g*v/2
def mZ (g g' v : ℝ) := neutral g g'*v/2

def weak (g x y w : ℝ) : WeakDoublet.Mat :=
  !![(g : ℂ)*w/2, g*((x : ℂ)-Complex.I*y)/2;
    g*((x : ℂ)+Complex.I*y)/2, -(g : ℂ)*w/2]

def derivative (g g' v x y w b : ℝ) :=
  generator (weak g x y w) (g'*b) (1/2) *ᵥ vacuum ((v / Real.sqrt 2 : ℝ) : ℂ)

def term (g g' v x y w b : ℝ) :=
  let D := derivative g g' v x y w b
  Complex.normSq (D 0) + Complex.normSq (D 1)

theorem expand (g g' v x y w b : ℝ) :
    term g g' v x y w b =
      (v^2/8) * (g^2 * (x^2+y^2) + (g*w-g'*b)^2) := by
  simp [term,derivative,WeakDoublet.generator,weak,vacuum,Matrix.mulVec_single,
    Complex.normSq_apply,Complex.div_ofNat_re,Complex.div_ofNat_im]
  have ht : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

def w3 (g g' z a : ℝ) := (g*z + g'*a)/neutral g g'
def hyper (g g' z a : ℝ) := (g*a - g'*z)/neutral g g'

theorem neutral_sq (g g' : ℝ) : neutral g g' ^ 2 = g^2 + g'^2 :=
  Real.sq_sqrt (by positivity)

variable {g g' : ℝ}

theorem pos (hg : 0 < g) (g' : ℝ) : 0 < neutral g g' := by
  unfold neutral
  positivity

theorem rotation (hg : 0 < g) (g' z a : ℝ) :
    w3 g g' z a ^ 2 + hyper g g' z a ^ 2 = z^2 + a^2 ∧
    g * w3 g g' z a - g' * hyper g g' z a = neutral g g' * z ∧
    g' * w3 g g' z a + g * hyper g g' z a = neutral g g' * a := by
  have hn := (pos hg g').ne'
  unfold w3 hyper
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> rw [neutral_sq] <;> ring

/-- Canonically normalized real modes have coefficient m²/2 in the
quadratic form. The two charged directions have equal mass, and there
is no term containing the photon field `a`. -/
theorem mass_terms (hg : 0 < g) (g' v x y z a : ℝ) :
    term g g' v x y (w3 g g' z a) (hyper g g' z a) =
    (mW g v ^ 2 * (x^2 + y^2) + mZ g g' v ^ 2 * z^2) / 2 := by
  rw [expand,(rotation hg g' z a).2.1]
  unfold mW mZ
  ring

theorem photon_only (hg : 0 < g) (g' : ℝ) {v : ℝ} (hv : 0 < v) (x y z a : ℝ) :
    term g g' v x y (w3 g g' z a) (hyper g g' z a) = 0 ↔
      x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [mass_terms hg]
  have hw : 0 < mW g v := by unfold mW; positivity
  have hz : 0 < mZ g g' v := by unfold mZ; have := pos hg g'; positivity
  rw [div_eq_zero_iff,or_iff_left (by norm_num),add_eq_zero_iff_of_nonneg
    (by positivity) (by positivity),mul_eq_zero,mul_eq_zero,
    or_iff_right (pow_ne_zero _ hw.ne'),or_iff_right (pow_ne_zero _ hz.ne'),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [and_assoc]

def electric (g g' : ℝ) := g*g'/neutral g g'
def zCharge (g g' t Y : ℝ) := (g^2*t - g'^2*Y)/neutral g g'

theorem currents (g g' t Y z a : ℝ) :
    g*t*w3 g g' z a + g'*Y*hyper g g' z a =
    zCharge g g' t Y * z + electric g g' * (t + Y) * a := by
  unfold w3 hyper zCharge electric
  ring

end
end FromAxioms.GaugeMasses
