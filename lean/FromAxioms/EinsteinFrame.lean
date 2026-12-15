import FromAxioms.GravityDensity
import FromAxioms.CurvedDoublet

/-!
# The mixed curvature term in a different metric variable

Write ρ for the squared Higgs norm. With nonzero gravitational coefficient
b, write the curvature coefficient b + ξρ as b w, where w = 1 + uρ.
In four dimensions rescale the metric by w and the volume by w². We
keep the exact Levi-Civita connection, its divergence term, and the
remainder. The order variable t records the engineering degree. In
particular ρ has degree two, its gradient has degree three and the
scalar kinetic tensor has degree four.
-/
namespace FromAxioms.EinsteinFrame
open Matrix Curvature FirstOrderAction PalatiniVariation
noncomputable section

theorem parameters (V : CurvedDoublet.Density) (hl : CurvedDoublet.leading V)
    (hn : V 1 0 0 ≠ V 0 0 0) :
    ∃ a m l b u : ℝ, b ≠ 0 ∧ ∀ R x y,
      let ρ := HiggsTerms.radiusSq x y
      V R x y = a + m*ρ + l*ρ^2 + R*b*(1+u*ρ) := by
  obtain ⟨a,m,l,b,ξ,rfl⟩ := CurvedDoublet.classify V hl
  have hb : b ≠ 0 := by
    intro h
    apply hn
    simp [CurvedDoublet.form,HiggsTerms.radiusSq,h]
  refine ⟨a,m,l,b,ξ/b,hb,?_⟩
  intro R x y
  dsimp only [CurvedDoublet.form]
  field_simp

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (δ : Fin 4 → Derivation ℝ A A) (g gi : Mat 4 A) (s : A)
    {w v : A} (unit : w*v = 1)

omit [Algebra ℝ A] in
include unit in
theorem metric (hg : gᵀ = g) (hi : g * gi = 1) (hs : s^2 = -g.det) :
    (w • g)ᵀ = w • g ∧ (w • g) * (v • gi) = 1 ∧ (w^2*s)^2 = -(w • g).det := by
  rw [transpose_smul,hg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,unit,one_smul,hi,
    det_smul,Fintype.card_fin,mul_pow,hs]
  exact ⟨rfl,rfl,by ring⟩

omit [Algebra ℝ A] in
include unit in
theorem gauge (F : Mat 4 A) :
    w^2*s * Maxwell.invariant (v • gi) F = s * Maxwell.invariant gi F := by
  simp only [Maxwell.invariant,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,smul_eq_mul]
  rw [show ∀ z : A, w^2*s*(v*(v*z)) = (w*v)^2*(s*z) by intros; ring,unit,one_pow,one_mul]

def shift (v : A) (z : Fin 4 → A) : Conn 4 A := fun c a b => (1/2:ℝ) •
  ∑ i, v * gi a i * (z c * g i b + z b * g i c - z i * g c b)

include unit in
theorem connection (t : A) (z : Fin 4 → A) (dw : ∀ i, δ i w = t^3 * z i) :
    leviCivita δ (w • g) (v • gi) = leviCivita δ g gi + t^3 • shift g gi v z := by
  funext c
  ext a b
  simp only [leviCivita,shift,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Derivation.leibniz,dw]
  simp only [Algebra.smul_def]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (algebraMap ℝ A (1/2) * gi a i *
    (δ c (g i b) + δ b (g i c) - δ i (g c b))) * unit

omit [Algebra ℝ A] in
private theorem quadratic (P : Conn 4 A) (t : A) :
    product (t • P) (t • P) = t^2 • product P P := by
  ext i j
  simp only [product,of_apply,Pi.smul_apply,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_sub,sq,mul_assoc]

omit [Algebra ℝ A] in
private theorem scaled (P : Conn 4 A) (t : A) (a : Fin 4) :
    current (t • P) a = t • current P a := by
  ext i j
  simp only [current,of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,mul_ite,
    mul_zero,Finset.mul_sum]

def surface (w : A) (P : Conn 4 A) :=
  ∑ a, δ a (w * pair (s • gi) (current P a))

private theorem divergence (t : A) (z : Fin 4 → A) (dw : ∀ i, δ i w = t^3 * z i)
    (Q : Conn 4 A) :
    w * boundary δ (t^3 • Q) (s • gi) =
      surface δ gi s w (t^3 • Q) - t^6 * ∑ a, z a * pair (s • gi) (current Q a) := by
  rw [boundary,surface,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.leibniz,dw,smul_eq_mul,smul_eq_mul,scaled,
    pair_comm _ (t^3 • _),pair_smul,pair_comm (current Q a)]
  ring

def curvatureDensity := s * Curvature.scalar δ (leviCivita δ g gi) gi

include unit in
theorem transform (hg : gᵀ = g) (hi : g * gi = 1) (hv : Volume δ (leviCivita δ g gi) s)
    (t : A) (z : Fin 4 → A) (dw : ∀ i, δ i w = t^3 * z i) :
    ∃ k : A, curvatureDensity δ (w • g) (v • gi) (w^2*s) =
      w * curvatureDensity δ g gi s +
        surface δ gi s w (t^3 • shift g gi v z) + t^6*k := by
  let Γ := leviCivita δ g gi
  let Q := shift g gi v z
  let P := t^3 • Q
  have ht := leviCivita_torsion_free δ g gi hg
  have hc := leviCivita_compatible δ g gi hg hi
  have hr : curvatureDensity δ (w • g) (v • gi) (w^2*s) =
      w * pair (s • gi) (ricci δ (Γ + P)) := by
    rw [curvatureDensity,connection δ g gi unit t z dw]
    change w^2*s * pair (v • gi) (ricci δ (Γ + P)) = _
    rw [pair_smul,pair_smul]
    rw [show ∀ x : A, w^2*s*(v*x) = w*(s*x)*(w*v) by intros; ring,unit,mul_one]
  have hq : pair (s • gi) (product P P) = t^6 * pair (s • gi) (product Q Q) := by
    rw [show P = t^3 • Q from rfl,quadratic,pair_comm _ (_ • _),pair_smul,
      pair_comm (product Q Q),← pow_mul]
  refine ⟨w * pair (s • gi) (product Q Q) -
      ∑ a, z a * pair (s • gi) (current Q a),?_⟩
  rw [hr,increment,pair_add,pair_add,palatini δ Γ P g gi s hi ht hc hv,hq,
    mul_add,mul_add,divergence δ gi s t z dw Q]
  change w * (pair (s • gi) (ricci δ Γ)) + (surface δ gi s w P - _) + _ =
    w * (s * pair gi (ricci δ Γ)) + surface δ gi s w P + _
  rw [pair_smul]
  ring

def potential (a m l ρ : A) := a + m*ρ + l*ρ^2

/-- The density for the scalar, gauge and gravitational terms. The
argument u controls the coupling of the scalar norm to curvature. -/
def action (a m l b c u ρ : A) (M F : Mat 4 A) :=
  b * (1+u*ρ) * curvatureDensity δ g gi s +
    s * (potential a m l ρ + pair gi M + c * Maxwell.invariant gi F)

omit [Algebra ℝ A] in
theorem coefficients (a m l u ρ : A) :
    let m' := m - 2*u*a
    let l' := l - 2*u*m + 3*u^2*a
    (1+u*ρ)^2 * potential a m' l' ρ =
      potential a m l ρ + ρ^3 * (2*u*l' + u^2*m' + u^2*l'*ρ) := by
  dsimp only [potential]
  ring

omit [Algebra ℝ A] in
include unit in
theorem kinetic (t : A) (M : Mat 4 A) :
    w^2*s * pair (v • gi) (t^4 • M) = w * s * t^4 * pair gi M := by
  rw [pair_smul,pair_comm gi,pair_smul,pair_comm M]
  linear_combination w * s * t^4 * pair gi M * unit

include unit in
/-- In the new variable the curvature coefficient is constant. The
mass and quartic coefficients are shifted and the gauge coefficient
is identical. This is an exact identity with the surface term retained. -/
theorem leading (hg : gᵀ = g) (hi : g * gi = 1) (hv : Volume δ (leviCivita δ g gi) s)
    (t r a m l b c u : A) (M F : Mat 4 A) (z : Fin 4 → A)
    (hw : w = 1 + u*(t^2*r)) (dw : ∀ i, δ i w = t^3*z i) :
    ∃ k : A,
      action δ (w • g) (v • gi) (w^2*s) a (m-2*u*a) (l-2*u*m+3*u^2*a) b c 0
          (t^2*r) (t^4 • M) F =
        action δ g gi s a m l b c u (t^2*r) (t^4 • M) F +
          b * surface δ gi s w (t^3 • shift g gi v z) + t^6*k := by
  obtain ⟨k,hk⟩ := transform δ g gi s unit hg hi hv t z dw
  let m' := m-2*u*a
  let l' := l-2*u*m+3*u^2*a
  refine ⟨b*k + s*r^3 * (2*u*l' + u^2*m' + u^2*l'*(t^2*r)) + u*r*s*pair gi M,?_⟩
  rw [action,action,zero_mul,add_zero,mul_one,hk,
    mul_add (w^2*s),mul_add (w^2*s),kinetic gi s unit,
    mul_left_comm (w^2*s) c,gauge gi s unit,
    pair_comm gi (t^4 • M),pair_smul,pair_comm M]
  have hp := coefficients a m l u (t^2*r)
  dsimp only at hp
  rw [← hw] at hp
  rw [mul_right_comm (w^2) s (potential _ _ _ _),hp]
  dsimp only [m',l']
  rw [hw]
  ring

end
end FromAxioms.EinsteinFrame
