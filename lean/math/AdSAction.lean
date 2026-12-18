import math.AdSHyperboloid

/-!
# The global two-sided action and its exact kernel
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

variable {G : Type*} [Group G]

def action (G : Type*) [Group G] : G × G →* Equiv.Perm G where
  toFun p :=
    { toFun x := p.1 * x * p.2⁻¹
      invFun x := p.1⁻¹ * x * p.2
      left_inv x := by group
      right_inv x := by group }
  map_one' := by ext x; change 1 * x * (1:G)⁻¹ = x; group
  map_mul' p q := by
    ext x
    change p.1 * q.1 * x * (p.2 * q.2)⁻¹ = p.1 * (q.1 * x * q.2⁻¹) * p.2⁻¹
    group

theorem act (g h x : G) : action G (g,h) x = g * x * h⁻¹ := rfl

theorem joint [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (fun p : (G × G) × G => action G p.1 p.2) :=
  (continuous_fst.fst.mul continuous_snd).mul continuous_fst.snd.inv

theorem kernel {g h : G} : (g,h) ∈ (action G).ker ↔ g = h ∧ g ∈ Subgroup.center G := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro p
    have all (x : G) : g * x * h⁻¹ = x := DFunLike.congr_fun p x
    have e : g = h := mul_inv_eq_one.mp (by simpa using all 1)
    subst h
    exact ⟨rfl,Subgroup.mem_center_iff.mpr fun x => (mul_inv_eq_iff_eq_mul.mp (all x)).symm⟩
  · rintro ⟨rfl,hc⟩
    ext x
    rw [act,← Subgroup.mem_center_iff.mp hc x,mul_inv_cancel_right]
    rfl

theorem center {g : SL} : g ∈ Subgroup.center SL ↔ g = 1 ∨ g = -1 := by
  have n : scalar (Fin 2) (-1:ℝ) = -1 := by rw [map_neg,map_one]
  rw [Matrix.SpecialLinearGroup.mem_center_iff,Fintype.card_fin]
  constructor
  · rintro ⟨t,h,e⟩
    rcases sq_eq_one_iff.mp h with rfl | rfl
    · left
      exact Subtype.ext (by simpa using e.symm)
    · right
      rw [n] at e
      exact Subtype.ext e.symm
  · rintro (rfl|rfl)
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by norm_num,n⟩

theorem global_kernel (p : SL × SL) :
    p ∈ (action SL).ker ↔ p = (1,1) ∨ p = (-1,-1) := by
  obtain ⟨g,h⟩ := p
  rw [kernel,center]
  simp only [Prod.mk.injEq]
  grind


end
end Theory.AdSGlobal
