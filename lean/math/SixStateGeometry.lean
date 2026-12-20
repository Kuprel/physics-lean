import math.ShellSimplex

/-!
# Four spatial directions and the six-state threshold

At six or more distinct unit directions, every fit gives the same
dimension and hyperbolic distances. At five directions the simplex
construction confuses two and four, with distances arcosh 7 and arcosh 3.
-/
namespace Theory.SixStateGeometry
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real
open scoped Quaternion InnerProductSpace

theorem recover {n : ℕ} (hn : 6 ≤ n) (a b : Shell n) (h : a.table = b.table) :
    a.d = b.d ∧ a.distance = b.distance := by
  have dim : 1 + Module.finrank ℝ ℍ < Fintype.card (Fin n) := by
    rw [Quaternion.finrank_eq_four,Fintype.card_fin]
    omega
  obtain ⟨d,r⟩ := ShellRigidity.identify a.unit a.distinct b.unit b.distinct dim dim
    a.positive b.positive (by have := a.valid; omega) (by have := b.valid; omega)
    (fun i j => congrFun (congrFun h i) j)
  refine ⟨d,?_⟩
  funext i j
  rw [Shell.distance,Shell.distance,r]

theorem ambiguity : ∃ a b : Shell 5, a.table = b.table ∧ a.d = 2 ∧ b.d = 4 ∧
    ∀ i j, i ≠ j → a.distance i j = arcosh 7 ∧ b.distance i j = arcosh 3 := by
  obtain ⟨x,u,v,hx,hi,hu,hv,s,r⟩ := ShellRigidity.obstruction ℍ (m := 4)
    (by norm_num) Quaternion.finrank_eq_four
  refine ⟨⟨2,le_rfl,u,hu,x,hx,hi⟩,⟨4,by norm_num,v,hv,x,hx,hi⟩,
    funext fun i => funext (s i),rfl,rfl,fun i j h => ?_⟩
  exact ⟨congrArg arcosh (r i j h).1,congrArg arcosh (r i j h).2⟩

theorem solution : UnsolvedTargets.sixStateGeometry := by
  refine ⟨recover le_rfl,?_⟩
  obtain ⟨a,b,h,d,e,r⟩ := ambiguity
  refine ⟨a,b,h,by rw [d,e]; norm_num,?_⟩
  intro eq
  obtain ⟨l,k⟩ := r 0 1 (by decide)
  rw [eq,k] at l
  have z := congrArg cosh l
  rw [cosh_arcosh (by norm_num),cosh_arcosh (by norm_num)] at z
  norm_num at z

end
end Theory.SixStateGeometry
