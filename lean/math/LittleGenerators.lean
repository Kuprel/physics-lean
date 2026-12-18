import math.LittleCasimirs

/-!
# Differentiated little-group actions on the two reference fibers
-/
namespace Theory.PauliLubanski
open Complex
noncomputable section

open Matrix

def Stabilizes (k : Four) (X : Mat) :=
  X *ᵥ k = 0 ∧ ∀ v w : Four, pair (X *ᵥ v) w + pair v (X *ᵥ w) = 0

theorem dual_stabilizes (k t : Four) : Stabilizes k (dual k t) := ⟨fixes k t,skew k t⟩

theorem lie_skew (x y z u v w : ℝ) : ∀ q r : Four,
    pair (lie x y z u v w *ᵥ q) r + pair q (lie x y z u v w *ᵥ r) = 0 := by
  intro q r
  simp [lie,pair_eq,dotProduct,Fin.sum_univ_four]
  ring

theorem rotations (m : ℝ) :
    Stabilizes (rest m) Jx ∧ Stabilizes (rest m) Jy ∧ Stabilizes (rest m) Jz := by
  refine ⟨⟨?_,lie_skew _ _ _ _ _ _⟩,⟨?_,lie_skew _ _ _ _ _ _⟩,⟨?_,lie_skew _ _ _ _ _ _⟩⟩
  all_goals
    funext i
    fin_cases i <;> simp [rest,Jx,Jy,Jz,lie,mulVec,dotProduct,Fin.sum_univ_four]

theorem ray_generators : Stabilizes ray Jz ∧ Stabilizes ray A ∧ Stabilizes ray B := by
  have h (t) := dual_stabilizes ray t
  simp_rw [ray_formula] at h
  exact ⟨by simpa using h ![1,0,0,0],by simpa using h ![0,0,-1,0],
    by simpa using h ![0,1,0,0]⟩

theorem rotation_brackets :
    Jx*Jy-Jy*Jx = Jz ∧ Jy*Jz-Jz*Jy = Jx ∧ Jz*Jx-Jx*Jz = Jy := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Jx,Jy,Jz,lie]

theorem ray_brackets : Jz*A-A*Jz = B ∧ Jz*B-B*Jz = -A ∧ A*B-B*A = 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [A,B,Jx,Jy,Jz,Kx,Ky,lie]

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The actual domain of the fiber action. -/
def little (k : Four) : Submodule ℝ Mat where
  carrier := {X | Stabilizes k X}
  zero_mem' := by simp [Stabilizes,pair_eq]
  add_mem' := by
    intro X Y hX hY
    refine ⟨by rw [add_mulVec,hX.1,hY.1,add_zero],?_⟩
    intro v w
    have hx := hX.2 v w
    have hy := hY.2 v w
    simp only [add_mulVec,pair_eq,Pi.add_apply] at *
    linear_combination hx + hy
  smul_mem' := by
    intro c X hX
    refine ⟨by rw [smul_mulVec,hX.1,smul_zero],?_⟩
    intro v w
    have hx := hX.2 v w
    simp only [smul_mulVec,pair_eq,Pi.smul_apply,smul_eq_mul] at *
    linear_combination c * hx

theorem extend {k : Four} (d : little k →ₗ[ℝ] R) :
    ∃ D : Differential R, D.comp (little k).subtype = d :=
  LinearMap.exists_extend d

theorem intrinsic {L : Mat} (hL : Frame L) (k : Four) {D D' : Differential R}
    (h : D.comp (little k).subtype = D'.comp (little k).subtype) :
    response (L *ᵥ k) L D = response (L *ᵥ k) L D' := by
  apply LinearMap.ext
  intro t
  obtain ⟨u,rfl⟩ := (show ∃ u, t = L *ᵥ u from ⟨_,(hL.onto t).symm⟩)
  rw [transport hL,transport hL]
  exact LinearMap.congr_fun h ⟨dual k u,dual_stabilizes k u⟩

/-- The orbital derivative and the derivative of the chosen frame both
depend linearly on the momentum tangent. They make no contribution to W. -/
theorem orbital_cancellation (p t : Four) (L : Mat) (D : Differential R)
    (orbital : Four →ₗ[ℝ] R) (frameDerivative : Four →ₗ[ℝ] Mat) :
    orbital (dual p t *ᵥ p) +
      D (L⁻¹ * (dual p t * L - frameDerivative (dual p t *ᵥ p))) = response p L D t := by
  rw [fixes,map_zero,map_zero,sub_zero,zero_add,← Matrix.mul_assoc]
  rfl

theorem null_transport (D : Differential R) (ha : D A = 0) (hb : D B = 0)
    {L : Mat} (hL : Frame L) (i : Fin 4) :
    component (response (L *ᵥ ray) L D) i = (L *ᵥ ray) i • D Jz := by
  have hform (t : Four) : response (L *ᵥ ray) L D t = pair (L *ᵥ ray) t • D Jz := by
    obtain ⟨u,rfl⟩ := (show ∃ u, t = L *ᵥ u from ⟨_,(hL.onto t).symm⟩)
    rw [transport hL,hL.isometry,null_orthogonal D _ ha hb]
  rw [component,hform,pair_e,← mul_smul,← mul_assoc,
    show sign i * sign i = 1 by fin_cases i <;> simp [sign],one_mul]

variable [Algebra ℂ R]

/-- Hermitian-generator convention dU(X) = −i D(X) for a real
infinitesimal Lorentz matrix X. -/
def Represents (k : Four) (D : Differential R) :=
  ∀ X Y, Stabilizes k X → Stabilizes k Y → D X * D Y - D Y * D X = I • D (X*Y-Y*X)

theorem no_translation {D : Differential R} (h : Represents ray D)
    {j : ℂ} (he : D Jz = j • 1) : D A = 0 ∧ D B = 0 := by
  obtain ⟨hz,ha,hb⟩ := ray_generators
  have h1 := h Jz A hz ha
  have h2 := h Jz B hz hb
  rw [ray_brackets.1,he,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self] at h1
  rw [ray_brackets.2.1,he,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self,
    map_neg,smul_neg,eq_neg_iff_add_eq_zero,zero_add] at h2
  exact ⟨(smul_eq_zero.mp h2).resolve_left I_ne_zero,
    (smul_eq_zero.mp h1.symm).resolve_left I_ne_zero⟩


theorem helicity {D : Differential R} (h : Represents ray D)
    {j : ℂ} (he : D Jz = j • 1) {L : Mat} (hL : Frame L) (i : Fin 4) :
    component (response (L *ᵥ ray) L D) i = (L *ᵥ ray) i • (j • (1:R)) := by
  obtain ⟨ha,hb⟩ := no_translation h he
  rw [null_transport D ha hb hL,he]

section Massive
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
variable {s m : ℝ} {D : Differential (Module.End ℂ V)}

structure MassiveSpin (m s : ℝ) (D : Differential (Module.End ℂ V)) : Prop where
  positive : 0 < m
  action : Represents (rest m) D
  highest : ∃ v : V, v ≠ 0 ∧ D Jz v = (s:ℂ) • v ∧ (D Jx + I • D Jy) v = 0
  irreducible : ∀ S : Submodule ℂ V, (∀ v ∈ S, D Jx v ∈ S) →
    (∀ v ∈ S, D Jy v ∈ S) → (∀ v ∈ S, D Jz v ∈ S) → S = ⊥ ∨ S = ⊤

theorem MassiveSpin.generators (h : MassiveSpin m s D) :
    SpinSpace (D Jx) (D Jy) (D Jz) s := by
  obtain ⟨hx,hy,hz⟩ := rotations m
  obtain ⟨hxy,hyz,hzx⟩ := rotation_brackets
  refine ⟨?_,?_,?_,h.highest,h.irreducible⟩
  · rw [h.action _ _ hx hy,hxy]
  · rw [h.action _ _ hy hz,hyz]
  · rw [h.action _ _ hz hx,hzx]

theorem massive (h : MassiveSpin m s D) {L : Mat} (hL : Frame L) :
    square (response (L *ᵥ rest m) L D) = (-(m^2)*s*(s+1)) • 1 := by
  rw [invariant hL,massive_square,← casimir,h.generators.square]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.smul_apply,Module.End.one_apply]
  rw [← smul_assoc,real_smul,← IsScalarTower.algebraMap_smul ℂ (-(m^2)*s*(s+1)) v]
  change _ = (↑(-(m^2)*s*(s+1):ℝ):ℂ) • v
  push_cast
  rw [mul_assoc]

end Massive


end
end Theory.PauliLubanski
