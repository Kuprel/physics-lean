import FromAxioms.BirkhoffNull

/-!
# Regular Schwarzschild coordinates, including the bifurcation sphere

For μ = 2m ≠ 0 put z = r F exp(r/μ). Its logarithmic u-derivative
is independent of v, so z = L(u) R(v). Rescale the two null derivatives
of r by these factors. The resulting U,V have nonzero coordinate
derivatives even where one or both derivatives of r vanish.
-/
namespace FromAxioms.Birkhoff.Patch
noncomputable section
open Matrix Curvature
variable {A : Type*} [CommRing A] [Algebra ℝ A] (X : Patch A)

def Radial (f : A) := X.D 2 f = 0 ∧ X.D 3 f = 0

/-- Elementary operations on smooth coordinate rectangles. `freeze`
evaluates at one fixed v and extends constantly in v. `Exp` acts by
pointwise real exponentiation. The kernel condition is connectedness.
-/
structure Rectangle where
  constants : ∀ f, X.Radial f → X.D 0 f = 0 → X.D 1 f = 0 → ∃ μ : ℝ, f = algebraMap ℝ A μ
  freeze : A →ₐ[ℝ] A
  fixed : ∀ f, X.D 1 f = 0 → freeze f = f
  free : ∀ f, X.D 1 (freeze f) = 0
  move : ∀ f, X.D 0 (freeze f) = freeze (X.D 0 f)
  angles : ∀ f, X.Radial f → X.Radial (freeze f)
  Exp : A → A
  nonzero : ∀ f, IsUnit (Exp f)
  chain : ∀ i f, X.D i (Exp f) = Exp f * X.D i f

theorem radial_mul {f k : A} (h : X.Radial f) (l : X.Radial k) : X.Radial (f*k) := by
  simp [Radial, Derivation.leibniz,h.1,h.2,l.1,l.2]

theorem radial_const (t : ℝ) : X.Radial (algebraMap ℝ A t) := by simp [Radial]

theorem radial_p : X.Radial X.p := by
  constructor
  · rw [p,X.comm 2 0,X.rθ,map_zero]
  · rw [p,X.comm 3 0,X.rφ,map_zero]

theorem radial_q : X.Radial X.q := by
  constructor
  · rw [q,X.comm 2 1,X.rθ,map_zero]
  · rw [q,X.comm 3 1,X.rφ,map_zero]

theorem radial_B : X.Radial X.B := by simp [Radial,X.dB,X.Fθ,X.Fφ]

theorem radial_mass : X.Radial X.twiceMass := by
  simp [Radial, twiceMass, two_mul, X.radial_p.1, X.radial_p.2, X.radial_q.1, X.radial_q.2,
    X.radial_B.1,X.radial_B.2,X.rθ,X.rφ]

theorem radial_inverse {f k : A} (h : X.Radial f) (hi : f*k = 1) : X.Radial k := by
  constructor
  · rw [reciprocal _ _ _ hi, h.1, mul_zero, neg_zero]
  · rw [reciprocal _ _ _ hi, h.2, mul_zero, neg_zero]

variable (R : X.Rectangle)

theorem factor (R : X.Rectangle) (z η : A) (hz : IsUnit z) (hr : X.Radial z)
    (he : X.D 0 z = η * z) (hη : X.D 1 η = 0) :
    ∃ L N : A, L*N = z ∧ X.D 1 L = 0 ∧ X.D 0 N = 0 ∧ X.Radial L ∧ X.Radial N ∧
      IsUnit L ∧ IsUnit N := by
  let L := R.freeze z
  have hu : IsUnit L := hz.map R.freeze
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  have e : X.D 0 L = η * L := by rw [show L = _ from rfl, R.move, he, map_mul, R.fixed _ hη]
  have hi : L*(w*z) = z := by rw [← mul_assoc,hw,one_mul]
  have hl : X.Radial L := R.angles _ hr
  refine ⟨L,w*z,hi,R.free _,?_,hl,X.radial_mul (X.radial_inverse hl hw) hr,hu,
    isUnit_of_mul_isUnit_right (hi.symm ▸ hz)⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, he, reciprocal _ _ _ hw, e]
  linear_combination -(η*w*z)*hw

def weight (ν : A) := X.r*X.F*R.Exp (ν*X.r)
def slope (ν : A) := X.a + X.p * (X.u + ν)

theorem log_derivative (ν : A) (hn : X.D 0 ν = 0) :
    X.D 0 (X.weight R ν) = X.slope ν * X.weight R ν := by
  have hr : X.D 0 X.r = X.p := rfl
  simp only [weight,slope, R.chain, Derivation.leibniz, smul_eq_mul, hr, hn, a]
  linear_combination -(X.r*X.D 0 X.F*R.Exp (ν*X.r))*X.fb - (X.p*X.F*R.Exp (ν*X.r))*X.ru

theorem slope_constant (h : X.Equations) (μ ν : A) (hm : X.twiceMass = μ)
    (hi : μ * ν = 1) (hn : X.D 1 ν = 0) : X.D 1 (X.slope ν) = 0 := by
  have hr : X.D 1 X.r = X.q := rfl
  suffices hh : 2 * X.D 1 (X.slope ν) = 0 by
    have hu : IsUnit (2 : A) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map
        (algebraMap ℝ A)
    exact hu.mul_left_cancel (hh.trans (mul_zero _).symm)
  rw [slope,map_add, h.uv, Derivation.leibniz, smul_eq_mul, smul_eq_mul,map_add,X.du,hr,hn]
  linear_combination (ν-X.u)*X.mixed_rate h μ hm - X.u^2*X.product μ hm - X.F*X.u^2*hi

theorem twice_unit (A : Type*) [CommRing A] [Algebra ℝ A] : IsUnit (2 : A) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map
    (algebraMap ℝ A)

theorem mass_product (μ : A) (hm : X.twiceMass = μ) :
    2 * X.r * X.p * X.q = X.F * (μ - X.r) := by
  rw [← hm, twiceMass]
  linear_combination -(2*X.r*X.p*X.q) * X.fb

theorem differentiate (h : X.Equations) (μ ν : A) (hm : X.twiceMass = μ)
    (hi : μ * ν = 1) (i : Fin 4) (hn : X.D i ν = 0)
    (b L N : A) (hL : L*N = X.weight R ν) (hN : X.D i N = 0) (hu : IsUnit N)
    (hb : X.D i X.r * b = X.p*X.q) (hd : X.D i b = X.D 1 X.p) :
    2 * X.D i (L * (X.B*b)) = -(ν * L) := by
  let e := R.Exp (ν*X.r)
  have he : X.D i e = e * (ν * X.D i X.r) := by
    rw [show e = _ from rfl, R.chain, Derivation.leibniz,hn,smul_zero,add_zero,smul_eq_mul]
  have h0 : L*(X.B*b)*N = X.r * e * b := by
    rw [mul_right_comm L, hL,weight]
    unfold e
    linear_combination (X.r * R.Exp (ν*X.r) * b) * X.fb
  have hv : 2 * X.D i (X.r * e * b) = -(ν * X.weight R ν) := by
    change _ = -(ν * (X.r*X.F*e))
    rw [Derivation.leibniz, Derivation.leibniz, he, hd]
    simp only [smul_eq_mul]
    linear_combination 2*e*(1+X.r*ν)*hb + e*X.angular h +
      e*ν*X.mass_product μ hm + e*X.F*hi
  rw [← h0, Derivation.leibniz, hN, smul_zero, zero_add, smul_eq_mul, ← hL] at hv
  apply hu.mul_left_cancel
  linear_combination hv

/-- Characterization of the local metric by a regular double-null
Schwarzschild chart. Only μ, r and exp(r/μ) need to be units. -/
def Kruskal (μ ν U V : A) :=
  μ * ν = 1 ∧ X.Radial U ∧ X.Radial V ∧ X.D 1 U = 0 ∧ X.D 0 V = 0 ∧
  IsUnit (X.D 0 U * X.D 1 V) ∧ U*V = (1-ν*X.r)*R.Exp (ν*X.r) ∧
  2 * μ^3 * X.D 0 U * X.D 1 V = X.r * X.F * R.Exp (ν*X.r)

theorem regular (h : X.Equations) (μ ν : A) (hm : X.twiceMass = μ)
    (hi : μ*ν = 1) (hn : ∀ i, X.D i ν = 0) :
    ∃ U V, X.Kruskal R μ ν U V := by
  have hz : IsUnit (X.weight R ν) :=
    ((IsUnit.of_mul_eq_one _ X.ru).mul (IsUnit.of_mul_eq_one _ X.fb)).mul (R.nonzero _)
  have hr : X.Radial (X.weight R ν) := by
    simp [Radial, weight, R.chain, hn, X.rθ, X.rφ, X.Fθ, X.Fφ]
  obtain ⟨L,N,hL,h1,h0,rl,rn,lu,nu⟩ := X.factor R _ _ hz hr
    (X.log_derivative R ν (hn 0)) (X.slope_constant h μ ν hm hi (hn 1))
  let U := -(2*ν) * (L*(X.B*X.q))
  let V := -(N*(X.B*X.p))
  have h2 (i) : X.D i (2:A) = 0 := by rw [show (2:A) = 1+1 by ring]; simp
  have du : X.D 0 U = ν^2*L := by
    have e := X.differentiate R h μ ν hm hi 0 (hn 0) X.q L N hL h0 nu rfl X.mixed
    simp only [U,Derivation.leibniz,smul_eq_mul,map_neg,h2,hn]
    simp only [Derivation.leibniz,smul_eq_mul] at e
    linear_combination -ν*e
  have dv : 2*X.D 1 V = ν*N := by
    have e := X.differentiate R h μ ν hm hi 1 (hn 1) X.p N L ((mul_comm _ _).trans hL)
      h1 lu (mul_comm X.q X.p) rfl
    rw [show V = _ from rfl,map_neg]
    linear_combination -e
  have jac : 2*μ^3 * X.D 0 U * X.D 1 V = X.weight R ν := by
    rw [du,← hL]
    calc
      _ = (μ*ν)^3 * L * N := by linear_combination μ^3*ν^2*L*dv
      _ = _ := by rw [hi,one_pow,one_mul]
  have jhu : IsUnit (X.D 0 U * X.D 1 V) := by
    rw [mul_assoc (2*μ^3)] at jac
    exact isUnit_of_mul_isUnit_right (jac.symm ▸ hz)
  refine ⟨U,V,hi,?_,?_,?_,?_,jhu,?_,jac⟩
  · exact X.radial_mul (by simp [Radial,hn,two_mul])
      (X.radial_mul rl (X.radial_mul X.radial_B X.radial_q))
  · have e := X.radial_mul rn (X.radial_mul X.radial_B X.radial_p)
    simp [Radial,V,e.1,e.2]
  · rw [show U = _ from rfl,Derivation.leibniz,Derivation.leibniz,
      (X.reciprocal_rates h).2,h1,map_neg,Derivation.leibniz,h2,hn]
    simp
  · rw [show V = _ from rfl,map_neg,Derivation.leibniz,(X.reciprocal_rates h).1,h0]
    simp
  · calc
      _ = ν * (L*N) * X.B^2 * (2*X.p*X.q) := by unfold U V; ring
      _ = (ν*μ - ν*X.r) * R.Exp (ν*X.r) * (X.F*X.B)^2 := by
        rw [hL, weight]
        linear_combination (ν*X.F*R.Exp (ν*X.r)*X.B^2)*X.mass_product μ hm
      _ = _ := by rw [mul_comm ν μ,hi,X.fb,one_pow,mul_one]

/-- The zero mass chart has metric −dt² + dr² + r²dΩ².
Its two-dimensional Jacobian determinant is 2pq = −F. -/
def Minkowski (t : A) :=
  X.Radial t ∧ X.D 0 t = X.p ∧ X.D 1 t = -X.q ∧ 2*X.p*X.q = -X.F

theorem flat (h : X.Equations) (hm : X.twiceMass = 0) (R : X.Rectangle) :
    ∃ t, X.Minkowski t := by
  have hp : X.D 1 X.p = 0 := by
    have e := X.mixed_rate h 0 hm
    rw [mul_zero,zero_mul,neg_zero] at e
    exact (twice_unit A).mul_left_cancel (e.trans (mul_zero _).symm)
  have ha := R.angles X.r ⟨X.rθ,X.rφ⟩
  refine ⟨R.freeze X.r + R.freeze X.r - X.r, ?_, ?_, ?_, ?_⟩
  · simp [Radial,ha.1,ha.2,X.rθ,X.rφ]
  · rw [map_sub,map_add,R.move, show X.D 0 X.r = X.p from rfl,R.fixed _ hp]
    abel
  · simp [R.free,q]
  · simpa using X.product 0 hm

/-- Local Birkhoff theorem on the spherical orbits. The branches
cover zero mass and both signs of nonzero mass. μ is twice the mass.
The positive-mass chart neither excises the horizon nor divides by
either null expansion. -/
theorem birkhoff (R : X.Rectangle) (hv : X.vacuum) :
    ∃ μ : ℝ, X.twiceMass = algebraMap ℝ A μ ∧
    ((μ = 0 ∧ ∃ t, X.Minkowski t) ∨
     (μ ≠ 0 ∧ ∃ U V, X.Kruskal R (algebraMap ℝ A μ) (algebraMap ℝ A μ⁻¹) U V)) := by
  have h := X.equations hv
  obtain ⟨hu,hv'⟩ := X.constant_mass h
  obtain ⟨μ,hm⟩ := R.constants _ X.radial_mass hu hv'
  refine ⟨μ,hm,?_⟩
  by_cases he : μ = 0
  · exact Or.inl ⟨he, X.flat h (by simpa [he] using hm) R⟩
  · refine Or.inr ⟨he,X.regular R h _ _ hm ?_ ?_⟩
    · rw [← map_mul,mul_inv_cancel₀ he,map_one]
    · intro i; simp

end
end FromAxioms.Birkhoff.Patch
