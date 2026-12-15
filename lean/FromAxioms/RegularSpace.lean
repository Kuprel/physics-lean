import FromAxioms.DensityControl

/-!
# The domain of the little-group action

Regular packets form a complex vector space stable under the spinor
group. The estimates hold for every momentum window of finite measure
and have constants independent of that window.
-/

namespace FromAxioms.RegularSpace
open MeasureTheory Filter Topology SpinFrame SpinPoincare
open SharpMass ShellDensity MomentumProjection RegularPacket DensityControl
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}
  {x y : H} {b c : ℝ}

theorem add_bound (a : Controls O x b) (d : Controls O y c) :
    Controls O (x+y) (b+c) := by
  intro s hs fin
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (a _ hs fin) (d _ hs fin))

theorem scalar_bound (a : Controls O x b) (z : ℂ) : Controls O (z • x) (‖z‖ * b) := by
  intro s hs fin
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a _ hs fin) (norm_nonneg _)

theorem add (a : Regular O x) (d : Regular O y) : Regular O (x+y) := by
  obtain ⟨⟨_,p,u⟩,v⟩ := a
  obtain ⟨⟨_,q,w⟩,t⟩ := d
  refine ⟨⟨_,add_nonneg p q,add_bound u w⟩,fun ε he => ?_⟩
  filter_upwards [v _ (half_pos he),t _ (half_pos he)] with A f g
  rw [map_add,add_sub_add_comm]
  simpa only [add_halves] using add_bound f g

theorem zero (O : Orbit h) : Regular O 0 := by
  refine ⟨⟨0,le_rfl,fun s hs _ => by simp⟩,fun ε he => ?_⟩
  exact Eventually.of_forall fun A s hs _ => by simp; positivity

theorem scalar (a : Regular O x) (z : ℂ) : Regular O (z • x) := by
  by_cases hz : z = 0
  · rw [hz,zero_smul]
    exact zero O
  obtain ⟨⟨_,p,u⟩,v⟩ := a
  have pos := norm_pos_iff.mpr hz
  refine ⟨⟨_,mul_nonneg pos.le p,scalar_bound u z⟩,fun ε he => ?_⟩
  filter_upwards [v _ (div_pos he pos)] with A f
  rw [map_smul,← smul_sub]
  simpa only [mul_div_cancel₀ _ pos.ne'] using scalar_bound f z

theorem move (a : Regular O x) (A : Spinor) : Regular O (R U A x) := by
  obtain ⟨⟨_,p,u⟩,v⟩ := a
  refine ⟨⟨_,p,control_motion O u A⟩,fun ε he => ?_⟩
  have e : Tendsto (fun g : Spinor => A⁻¹ * (g*A)) (𝓝 1) (𝓝 1) := by
    simpa [ContinuousAt] using (show Continuous (fun g : Spinor => A⁻¹ * (g*A)) by fun_prop).continuousAt
      (x := 1)
  filter_upwards [e.eventually (v ε he)] with g f
  have b := control_motion O f A
  rwa [map_sub,RegularPacket.R_mul,mul_inv_cancel_left,← RegularPacket.R_mul] at b

def space (O : Orbit h) : Submodule ℂ H where
  carrier := {x | Regular O x}
  zero_mem' := zero O
  add_mem' := add
  smul_mem' z _ a := scalar a z

def act (O : Orbit h) : Spinor →* Module.End ℂ (space O) where
  toFun A := {
    toFun x := ⟨R U A x.val, move x.property A⟩
    map_add' _ _ := Subtype.ext (map_add (R U A) _ _)
    map_smul' c _ := Subtype.ext (map_smul (R U A) c _) }
  map_one' := LinearMap.ext fun x => Subtype.ext (R_one x.val)
  map_mul' A B := LinearMap.ext fun x => Subtype.ext (RegularPacket.R_mul A B x.val).symm

end
end FromAxioms.RegularSpace
