import math.AdSColumns

/-!
# The simply connected covering space and its projection
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

open Complex (I)
open scoped Real

abbrev Plane := ℂ × ℝ

def unwrap : Plane → Punctured × ℝ :=
  Prod.map (fun z : ℂ => (⟨z.exp,z.exp_ne_zero⟩ : Punctured)) id

theorem unwrap_onto : Function.Surjective unwrap := by
  rintro ⟨z,t⟩
  exact ⟨(z.val.log,t),Prod.ext (Subtype.ext (Complex.exp_log z.2)) rfl⟩

def period : Plane := (2 * π * I,0)

theorem fibers (x y : Plane) : unwrap x = unwrap y ↔
    y + -x ∈ AddSubgroup.zmultiples period := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    have a : Complex.exp y.1 = Complex.exp x.1 := congrArg (fun p => p.1.val) h.symm
    have b : y.2 = x.2 := congrArg (fun p : Punctured × ℝ => p.2) h.symm
    obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp a
    refine ⟨n,Prod.ext ?_ ?_⟩
    · change n • ((2:ℂ)*π*I) = y.1 + -x.1
      rw [zsmul_eq_mul,e]
      ring
    · change n • (0:ℝ) = y.2 + -x.2
      simp [b]
  · rintro ⟨n,h⟩
    have a : n • ((2:ℂ)*π*I) = y.1 + -x.1 := congrArg Prod.fst h
    have b : n • (0:ℝ) = y.2 + -x.2 := congrArg Prod.snd h
    rw [zsmul_eq_mul] at a
    rw [smul_zero] at b
    apply Prod.ext
    · apply Subtype.ext
      apply Eq.symm
      exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,by rw [a]; ring⟩
    · change x.2 = y.2
      linarith

theorem unwrap_covering : IsCoveringMap unwrap := by
  have ho : IsOpenMap unwrap :=
    Complex.isCoveringMap_exp.isOpenMap.prodMap (fun s h => by simpa using h)
  have hc : Continuous unwrap := Complex.isCoveringMap_exp.continuous.prodMap continuous_id
  exact ((ho.isQuotientMap hc unwrap_onto).isAddQuotientCoveringMap_of_addSubgroup
    (AddSubgroup.zmultiples period) ⟨NormedSpace.discreteTopology_zmultiples _⟩
    (fun {x y} => fibers x y)).isCoveringMap

def project : Plane → SL := productChart.symm ∘ unwrap

theorem cover : IsCoveringMap project := unwrap_covering.homeomorph_comp productChart.symm

theorem onto : Function.Surjective project := productChart.symm.surjective.comp unwrap_onto

theorem project_zero : project 0 = 1 := by
  have e : unwrap 0 = productChart 1 := by
    apply Prod.ext
    · apply Subtype.ext
      change Complex.exp 0 = first 1
      rw [Complex.exp_zero]
      apply Complex.ext <;> simp [first]
    · change (0:ℝ) = parallel 1
      simp [parallel]
  rw [project,Function.comp_apply,e,productChart.symm_apply_apply]


end
end Theory.AdSGlobal
