import FromAxioms.ShellSmearing

/-!
# Scattering states and wavefunction normalization

The labels index distinct scalar wave packets with disjoint momentum
supports. Each packet is normalized in the free one-particle measure.
Its projection after acting on the vacuum with the interpolating field
is an unnormalized one-particle vector. The atom of the spectral measure
in the one-particle sector is its squared norm. This yields a factor
√Z on both incoming and outgoing legs by linearity of creation.
-/
namespace FromAxioms.ScalarPackets
open Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Theory (α E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  vacuum : E
  outgoing : α → Bool
  fieldVacuum : α → E
  oneParticle : E →L[ℂ] E
  projects : oneParticle.comp oneParticle = oneParticle
  symmetric : ∀ x y, ⟪oneParticle x,y⟫_ℂ = ⟪x,oneParticle y⟫_ℂ
  coupled : ∀ l, oneParticle (fieldVacuum l) ≠ 0
  create : α → E →ₗ[ℂ] E →ₗ[ℂ] E
  on_vacuum : ∀ l x, create l (oneParticle x) vacuum = oneParticle x

namespace Theory
variable (D : Theory α E)

def particle (l : α) := D.oneParticle (D.fieldVacuum l)
def residue (l : α) := ‖D.particle l‖^2
def weight (l : α) := Real.sqrt (D.residue l)
def normalized (l : α) := ((D.weight l:ℂ)⁻¹) • D.particle l

theorem atom (l : α) :
    ⟪D.fieldVacuum l, D.oneParticle (D.fieldVacuum l)⟫_ℂ = (D.residue l:ℂ) := by
  have hp : D.oneParticle (D.oneParticle (D.fieldVacuum l)) = D.oneParticle (D.fieldVacuum l) :=
    DFunLike.congr_fun D.projects (D.fieldVacuum l)
  rw [← show ⟪D.particle l,D.particle l⟫_ℂ = (D.residue l:ℂ) by
    simp [inner_self_eq_norm_sq_to_K,residue]]
  rw [particle,D.symmetric,hp]

theorem weight_pos (l : α) : 0 < D.weight l := by
  rw [weight,residue, Real.sqrt_sq (norm_nonneg _)]
  exact norm_pos_iff.mpr (D.coupled l)

theorem unit (l : α) : ‖D.normalized l‖ = 1 := by
  have hn : ‖D.particle l‖ ≠ 0 := norm_ne_zero_iff.mpr (D.coupled l)
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (D.weight_pos l),weight,residue,Real.sqrt_sq (norm_nonneg _),inv_mul_cancel₀ hn]

def state (f : α → E) (side : Bool) : List α → E
  | [] => D.vacuum
  | l :: ls =>
    if D.outgoing l = side then D.create l (f l) (state f side ls)
    else state f side ls

def raw := D.state D.particle
def physical := D.state D.normalized

/-- The amplitude is the inner product of independently prepared
outgoing and incoming states. -/
def amplitude (ls : List α) := ⟪D.physical true ls,D.physical false ls⟫_ℂ

theorem scaling (ls : List α) :
    ∃ u v : ℝ, u*v = (ls.map D.weight).prod ∧
      D.raw true ls = (u:ℂ) • D.physical true ls ∧
      D.raw false ls = (v:ℂ) • D.physical false ls := by
  induction ls with
  | nil => exact ⟨1,1,by simp,by simp [raw,physical,state],by simp [raw,physical,state]⟩
  | cons l ls ih =>
    obtain ⟨u,v,he,hl,hr⟩ := ih
    have hn : (D.weight l:ℂ) ≠ 0 := by exact_mod_cast (D.weight_pos l).ne'
    have h : D.particle l = (D.weight l:ℂ) • D.normalized l :=
      (smul_inv_smul₀ hn _).symm
    unfold physical raw at hl hr ⊢
    cases ho : D.outgoing l
    · refine ⟨u,D.weight l*v,by simp [← he];ring,?_,?_⟩
      · simpa [state,ho] using hl
      · simp only [state,ho,↓reduceIte,hr]
        rw [h,map_smul (D.create l),LinearMap.smul_apply,map_smul,smul_smul,Complex.ofReal_mul]
    · refine ⟨D.weight l*u,v,by simp [← he,mul_assoc],?_,?_⟩
      · simp only [state,ho,↓reduceIte,hl]
        rw [h,map_smul (D.create l),LinearMap.smul_apply,map_smul,smul_smul,Complex.ofReal_mul]
      · simpa [state,ho] using hr

theorem overlap (ls : List α) :
    ⟪D.raw true ls,D.raw false ls⟫_ℂ = ((ls.map D.weight).prod:ℝ) * D.amplitude ls := by
  obtain ⟨u,v,he,hl,hr⟩ := D.scaling ls
  rw [hl,hr,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← he,Complex.ofReal_mul,
    mul_assoc,amplitude]

end Theory

end
end FromAxioms.ScalarPackets
