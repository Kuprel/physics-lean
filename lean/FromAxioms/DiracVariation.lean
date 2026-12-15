import FromAxioms.CoupledAction

/-!
# A common density for the two equations of QED

Vary the row spinor independently and evaluate at the physical adjoint.
The potential variation is computed from the same minimal coupling.
The spinor variation keeps the divergence of the mixed current. The
curved Maxwell convention lowers the source index, with coefficient −e.
-/
namespace FromAxioms.DiracVariation
open Matrix Curvature QEDGauge
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (ι : ℂ →+* A) (C : A →+* A)
    (e m : ℝ) (P ψ : Spinor A)

def row := (C ∘ ψ) ᵥ* (-gamma ι 0)

def residual := dirac δ ι (ι (Complex.I * e)) P ψ + ι m • ψ

def density (ρ : Spinor A) :=
  MaxwellAction.density δ flat 1 P + ι Complex.I * (ρ ⬝ᵥ residual δ ι e m P ψ)

omit [Algebra ℝ A] in
theorem adjoint (φ : Spinor A) : row ι C ψ ⬝ᵥ φ = pair ι C ψ φ := by
  rw [row,pair,dotProduct_mulVec]

theorem row_test (ρ : Spinor A) :
    (∀ η, density δ ι e m P ψ (ρ+η) = density δ ι e m P ψ ρ) ↔
      dirac δ ι (ι (Complex.I * e)) P ψ = -ι m • ψ := by
  have hu : IsUnit (ι Complex.I) := (isUnit_iff_ne_zero.mpr Complex.I_ne_zero).map ι
  rw [neg_smul,← add_eq_zero_iff_eq_neg]
  change _ ↔ residual δ ι e m P ψ = 0
  constructor
  · intro h
    funext i
    have hh := hu.mul_left_cancel (add_left_cancel (h (Pi.single i 1)))
    rw [add_dotProduct,single_dotProduct,one_mul,add_eq_left] at hh
    exact hh
  · intro h η
    simp only [density,h,dotProduct_zero]

theorem increment (Z : Spinor A) :
    residual δ ι e m (P+Z) ψ - residual δ ι e m P ψ =
      ∑ μ, (-(ι (Complex.I * e))*Z μ) • (gamma ι μ *ᵥ ψ) := by
  rw [residual,residual,add_sub_add_right_eq_sub,dirac,dirac,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Matrix.mulVec_sub,← Matrix.mulVec_smul]
  congr 1
  funext i
  simp only [D,cov,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (real : ∀ r : ℝ, ι r = algebraMap ℝ A r)

include real in
theorem interaction (Z : Spinor A) :
    ι Complex.I * (row ι C ψ ⬝ᵥ
        (residual δ ι e m (P+Z) ψ - residual δ ι e m P ψ)) =
      -MaxwellAction.source flat 1 (source ι C (-e) ψ) Z := by
  rw [increment,adjoint,pair_sum_right,MaxwellAction.source,one_mul]
  simp only [← Finset.sum_mul]
  change _ = -∑ μ, (flat *ᵥ source ι C (-e) ψ) μ * Z μ
  rw [raise_source,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hi : ι Complex.I * ι Complex.I = -1 := by
    rw [← map_mul,Complex.I_mul_I,map_neg,map_one]
  rw [pair_smul_right,Pi.smul_apply,Algebra.smul_def,current,map_mul,real,map_neg]
  linear_combination -(algebraMap ℝ A e * Z μ * pair ι C ψ (gamma ι μ *ᵥ ψ)) * hi

def potentialTest :=
  let ρ := row ι C ψ
  ∀ Z, density δ ι e m (P+Z) ψ ρ - density δ ι e m P ψ ρ -
    MaxwellAction.density δ flat 1 Z = -MaxwellAction.flux δ flat 1 (Maxwell.fieldStrength δ P) Z

include real in
theorem potential_iff :
    potentialTest δ ι C e m P ψ ↔
      Maxwell.current δ 0 flat (Maxwell.fieldStrength δ P) = source ι C (-e) ψ := by
  rw [← CoupledAction.flat_iff]
  refine forall_congr' fun Z => ?_
  have hi := interaction δ ι C e m P ψ real Z
  rw [dotProduct_sub,mul_sub] at hi
  unfold density
  constructor
  · intro h
    linear_combination h - hi
  · intro h
    linear_combination h + hi

def tests := (∀ η, density δ ι e m P ψ (row ι C ψ + η) =
    density δ ι e m P ψ (row ι C ψ)) ∧ potentialTest δ ι C e m P ψ

include real in
theorem equations : tests δ ι C e m P ψ ↔ MaxwellDirac δ ι C e m P ψ :=
  and_congr (row_test δ ι e m P ψ _) (potential_iff δ ι C e m P ψ real)

include real in
theorem gauge (hd : Commuting δ) (χ u : A) (hu : PhaseLaw δ (ι (Complex.I * e)) χ u)
    (hc : C u * u = 1) (h : tests δ ι C e m P ψ) :
    tests δ ι C e m (P + Maxwell.grad δ χ) (u • ψ) := by
  rw [equations δ ι C _ _ _ _ real] at h ⊢
  exact maxwell_dirac_gauge δ ι C hd e m P ψ χ u hu hc h

theorem example_solution (e : ℝ) :
    tests polyD polyConst polyConj e 0 (examplePotential e) exampleSpinor := by
  refine (equations _ _ _ _ _ _ _ ?_).mpr (example_maxwell_dirac e)
  intro r
  rw [MvPolynomial.algebraMap_apply,Complex.coe_algebraMap]
  rfl

def spinorTest :=
  ∀ φ, density δ ι e m P (ψ+φ) (row ι C ψ) - density δ ι e m P ψ (row ι C ψ) =
    ι Complex.I * ∑ μ, δ μ (pair ι C ψ (gamma ι μ *ᵥ φ))

theorem spinor (hι : ∀ μ z, δ μ (ι z) = 0) (hC : ∀ μ z, δ μ (C z) = C (δ μ z))
    (hcomp : ∀ z, C (ι z) = ι (star z)) (hP : ∀ μ, C (P μ) = P μ)
    (h : dirac δ ι (ι (Complex.I * e)) P ψ = -ι m • ψ) :
    spinorTest δ ι C e m P ψ := by
  intro φ
  have hc : C (ι (Complex.I * e)) = -ι (Complex.I * e) := by simp [hcomp]
  have hm : C (ι m) = ι m := by simp [hcomp]
  have hδ : dirac δ ι (ι (Complex.I * e)) P (ψ+φ) =
      dirac δ ι (ι (Complex.I * e)) P ψ + dirac δ ι (ι (Complex.I * e)) P φ := by
    simp only [dirac,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    simp only [D,cov,Pi.add_apply,map_add]
    ring
  have hd : (∑ μ, δ μ (pair ι C ψ (gamma ι μ *ᵥ φ))) =
      -pair ι C (dirac δ ι (ι (Complex.I * e)) P ψ) φ +
        pair ι C ψ (dirac δ ι (ι (Complex.I * e)) P φ) := by
    simp only [pair_derivative δ ι C hι hC _ hc P hP,D_gamma δ ι hι,dirac,
      pair_sum_left,pair_sum_right,pair_adjoint ι C hcomp,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,neg_neg]
  rw [density,density,add_sub_add_left_eq_sub,← mul_sub,hd,h,pair_smul_left,map_neg,hm,
    neg_mul,neg_neg,residual,residual,hδ,smul_add]
  simp only [dotProduct_add,adjoint,pair_smul_right]
  ring

include real in
theorem stationary_iff (hι : ∀ μ z, δ μ (ι z) = 0) (hC : ∀ μ z, δ μ (C z) = C (δ μ z))
    (hcomp : ∀ z, C (ι z) = ι (star z)) (hP : ∀ μ, C (P μ) = P μ) :
    tests δ ι C e m P ψ ∧ spinorTest δ ι C e m P ψ ↔ MaxwellDirac δ ι C e m P ψ := by
  rw [equations δ ι C _ _ _ _ real]
  exact ⟨And.left,fun h => ⟨h,spinor δ ι C e m P ψ hι hC hcomp hP h.1⟩⟩

end
end FromAxioms.DiracVariation
