import math.HiggsOrbit

/-!
# Higgs mass, kinetic normalization and self-interaction

The potential fixes the vacuum radius. Each component of the
covariant derivative has a radial square and a gauge square
with no cross term. Thus the second derivative of the potential
uses the canonically normalized real field.
-/
namespace Theory.HiggsOrbit
open Matrix WeakDoublet GaugeMasses
noncomputable section

def potential (l v : ℝ) (H : Vec) := l * (lengthSq H - v^2/2)^2

def energy (l v h : ℝ) := potential l v (aligned v h)

theorem vacuum_minimum {l v : ℝ} (hl : 0 < l) (hv : 0 < v) (H : Vec) :
    0 ≤ potential l v H ∧ (potential l v H = 0 ↔
      ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, U *ᵥ H = aligned v 0) := by
  refine ⟨mul_nonneg hl.le (sq_nonneg _),?_⟩
  constructor
  · intro h
    obtain ⟨t,⟨ht,U,hu,e⟩,_⟩ := unitary_gauge v H
    unfold potential at h
    rw [← invariant (mem_specialUnitaryGroup_iff.mp hu).1 H,e,lower_length] at h
    have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hl.ne'))
    have eq := (sq_eq_sq₀ (by linarith : 0 ≤ v+t) hv.le).mp
      (by linarith : (v+t)^2 = v^2)
    exact ⟨U,hu,by rw [e,show t = 0 by linarith]⟩
  · rintro ⟨U,hu,e⟩
    rw [potential,← invariant (mem_specialUnitaryGroup_iff.mp hu).1 H,e,lower_length]
    ring

theorem expansion (l v h : ℝ) :
    energy l v h = (2*l*v^2)*h^2/2 + (l*v*h^3 + l*h^4/4) := by
  rw [energy,potential,lower_length]
  ring

theorem derivative_energy (l v h : ℝ) :
    HasDerivAt (energy l v) (2*l*v^2*h + 3*l*v*h^2 + l*h^3) h := by
  simp_rw [funext (expansion l v)]
  convert! (((hasDerivAt_id' h).pow 2 |>.const_mul (2*l*v^2) |>.div_const 2).add
    (((hasDerivAt_id' h).pow 3 |>.const_mul (l*v)).add
      ((hasDerivAt_id' h).pow 4 |>.const_mul l |>.div_const 4))) using 1
  ring

theorem mass_sq {l v : ℝ} (hl : 0 < l) (hv : 0 < v) :
    deriv (energy l v) 0 = 0 ∧ deriv (deriv (energy l v)) 0 = 2*l*v^2 ∧
      0 < 2*l*v^2 := by
  have d : deriv (energy l v) = fun h => 2*l*v^2*h + 3*l*v*h^2 + l*h^3 :=
    funext fun h => (derivative_energy l v h).deriv
  rw [d]
  refine ⟨by ring,?_,by positivity⟩
  have e := (((hasDerivAt_id' (0:ℝ)).const_mul (2*l*v^2)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (3*l*v))).add
      (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul l)
  simpa using! e.deriv

theorem tangent (v h t : ℝ) :
    aligned v (h+t) = aligned v h + aligned 0 t := by
  funext i
  fin_cases i <;> simp [aligned,vacuum]
  ring

def covariant (v h t g g' x y w b : ℝ) : Vec :=
  aligned 0 t + Complex.I • derivative g g' (v+h) x y w b

def kinetic (v h t g g' x y w b : ℝ) :=
  let D := covariant v h t g g' x y w b
  Complex.normSq (D 0) + Complex.normSq (D 1)

theorem canonical (v h t g g' x y w b : ℝ) :
    kinetic v h t g g' x y w b = t^2/2 + term g g' (v+h) x y w b := by
  let D := derivative g g' (v+h) x y w b
  have hi : (D 1).im = 0 := by
    simp [D,derivative,generator,weak,vacuum,Matrix.mulVec_single,Complex.div_ofNat_im]
  have u : Complex.normSq (Complex.I * D 0) = Complex.normSq (D 0) := by
    rw [map_mul,Complex.normSq_I,one_mul]
  have e : Complex.normSq (((t/Real.sqrt 2:ℝ):ℂ) + Complex.I * D 1) =
      t^2/2 + Complex.normSq (D 1) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_mul_re,Complex.I_mul_im,hi,neg_zero,add_zero,zero_add,
      zero_pow (by decide : 2 ≠ 0),← sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he : aligned 0 t 1 = ((t/Real.sqrt 2:ℝ):ℂ) := by simp [aligned,vacuum]
  change Complex.normSq (aligned 0 t 0 + Complex.I * D 0) +
    Complex.normSq (aligned 0 t 1 + Complex.I * D 1) =
    t^2/2 + (Complex.normSq (D 0) + Complex.normSq (D 1))
  rw [he,show aligned 0 t 0 = 0 by simp [aligned,vacuum],zero_add,u,e]
  abel

theorem physical {g : ℝ} (hg : 0 < g) (v h t g' x y z a : ℝ) :
    kinetic v h t g g' x y (w3 g g' z a) (hyper g g' z a) =
      t^2/2 + (mW g (v+h) ^ 2 * (x^2+y^2) + mZ g g' (v+h) ^ 2 * z^2)/2 := by
  rw [canonical,mass_terms hg]

end
end Theory.HiggsOrbit
