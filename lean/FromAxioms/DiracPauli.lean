import FromAxioms.VectorCovariants

/-!
# Two on-shell electromagnetic form factors

Current conservation eliminates the longitudinal covariant at
non-null momentum transfer. The same coefficients work for every
choice of external spins. No nonzero spinor overlap is needed.
-/
namespace FromAxioms.FormFactor
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate

variable {p k : Four} {u v : Spinor} {m : ℝ}

theorem conserved (h : External m p k u v) : J (k-p) u v = 0 := by
  rw [J,G_sub,sandwich_sub,← mul_one (G k),← one_mul (G p),h.outgoing,h.incoming,sub_self]

theorem equal_mass (h : dot p p = dot k k) :
    g k (k-p) = -g p (k-p) ∧ g (k-p) (k-p) = -2*g p (k-p) := by
  have h₁ : dot k (k-p) = -dot p (k-p) := by
    simp only [QED.dot_expand,Pi.sub_apply] at *
    linarith
  have h₂ : dot (k-p) (k-p) = -2*dot p (k-p) := by
    simp only [QED.dot_expand,Pi.sub_apply] at *
    linarith
  simp only [g,h₁,h₂]
  push_cast
  constructor <;> ring

theorem decomposition (hm : 0 < m) {M : Current} (h : Vector p k M)
    (he : dot p p = dot k k) (hq : g (k-p) (k-p) ≠ 0)
    (hw : ∀ u v, External m p k u v → sandwich u v (M (k-p)) = 0) :
    ∃ f₁ f₂ : ℂ, ∀ u v, External m p k u v → ∀ a,
      sandwich u v (M a) = sandwich u v (vertex m (k-p) a f₁ f₂) := by
  obtain ⟨A,B,C,hr⟩ := (reduce m h).1
  obtain ⟨h₁,h₂⟩ := equal_mass he
  have hd : g p (k-p) ≠ 0 := fun hzero => hq (by rw [h₂,hzero,mul_zero])
  refine ⟨A+2*m*B,-2*m*B,?_⟩
  intro u v hu a
  have ht := hw u v hu
  rw [hr u v hu,conserved hu,h₁] at ht
  have hs : (B-C)*S u v = 0 := by
    apply (mul_eq_zero.mp (show g p (k-p) * ((B-C)*S u v) = 0 by linear_combination ht)).resolve_left hd
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hr u v hu,vertex,sandwich_add,scalar,scalar,gordon hm hu,J]
  field_simp
  linear_combination -g k a * hs


end
end FromAxioms.FormFactor
