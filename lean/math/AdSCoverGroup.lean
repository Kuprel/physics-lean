import math.AdSProjection

/-!
# Lifting the group operations to the universal cover
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

/-- The type synonym keeps the lifted group law distinct from vector addition. -/
def Universal := Plane

namespace Universal

instance : TopologicalSpace Universal := inferInstanceAs (TopologicalSpace Plane)
instance : T2Space Universal := inferInstanceAs (T2Space Plane)
instance : SimplyConnectedSpace Universal := inferInstanceAs (SimplyConnectedSpace Plane)
instance : LocallyPathConnectedSpace Universal := inferInstanceAs (LocallyPathConnectedSpace Plane)
instance : One Universal := ⟨(0:Plane)⟩

def π : Universal → SL := project

theorem covering : IsCoveringMap π := cover
theorem surjective : Function.Surjective π := onto
theorem identity : π 1 = 1 := project_zero

theorem lifts {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (f : Z → SL) (hf : Continuous f) (z : Z) (e : f z = 1) :
    ∃ F : C(Z,Universal), F z = 1 ∧ ∀ x, π (F x) = f x := by
  obtain ⟨F,⟨h,k⟩,_⟩ := covering.existsUnique_continuousMap_lifts
    ⟨f,hf⟩ z 1 (identity.trans e.symm)
  exact ⟨F,h,fun x => congrFun k x⟩

theorem product_lift :
    ∃ F : C(Universal × Universal,Universal), F (1,1) = 1 ∧
      ∀ x, π (F x) = π x.1 * π x.2 := by
  let _ : SimplyConnectedSpace (Universal × Universal) :=
    inferInstanceAs (SimplyConnectedSpace (Plane × Plane))
  exact lifts _ ((covering.continuous.comp continuous_fst).mul
    (covering.continuous.comp continuous_snd)) (1,1) (by simp [identity])

theorem inverse_lift :
    ∃ F : C(Universal,Universal), F 1 = 1 ∧ ∀ x, π (F x) = (π x)⁻¹ :=
  lifts _ covering.continuous.inv 1 (by simp [identity])

instance : Mul Universal := ⟨fun x y => product_lift.choose (x,y)⟩
instance : Inv Universal := ⟨inverse_lift.choose⟩

theorem π_mul (x y : Universal) : π (x*y) = π x * π y := product_lift.choose_spec.2 (x,y)
theorem π_inv (x : Universal) : π x⁻¹ = (π x)⁻¹ := inverse_lift.choose_spec.2 x
theorem one_one : (1:Universal) * 1 = 1 := product_lift.choose_spec.1
theorem inverse_one : (1:Universal)⁻¹ = 1 := inverse_lift.choose_spec.1

instance : ContinuousMul Universal := ⟨product_lift.choose.continuous⟩
instance : ContinuousInv Universal := ⟨inverse_lift.choose.continuous⟩

theorem unique {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (f g : Z → Universal) (cf : Continuous f) (cg : Continuous g)
    (z : Z) (hz : f z = g z) (eq : ∀ x, π (f x) = π (g x)) : f = g :=
  covering.eq_of_comp_eq cf cg (funext eq) z hz

theorem assoc (x y z : Universal) : x*y*z = x*(y*z) := by
  have e := unique (fun p : Universal × Universal × Universal => p.1 * p.2.1 * p.2.2)
    (fun p => p.1 * (p.2.1 * p.2.2)) (by fun_prop) (by fun_prop) (1,1,1)
    (by simp [one_one]) (by intro p; simp [π_mul,mul_assoc])
  exact congrFun e (x,y,z)

theorem left_id (x : Universal) : 1*x = x := by
  have e := unique (fun y : Universal => 1*y) id (by fun_prop) continuous_id 1
    one_one (by intro p; simp [π_mul,identity])
  exact congrFun e x

theorem left_inv (x : Universal) : x⁻¹*x = 1 := by
  have e := unique (fun y : Universal => y⁻¹*y) (fun _ => 1) (by fun_prop) continuous_const 1
    (by simp [inverse_one,one_one]) (by intro p; simp [π_mul,π_inv,identity])
  exact congrFun e x

instance : Group Universal := Group.ofLeftAxioms assoc left_id left_inv
instance : IsTopologicalGroup Universal := IsTopologicalGroup.mk

def projection : Universal →* SL where
  toFun := π
  map_one' := identity
  map_mul' := π_mul

end Universal


end
end Theory.AdSGlobal
