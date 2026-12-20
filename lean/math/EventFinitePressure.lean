import math.EventFortyEightErrors

/-!
# The finite metric outputs also determine the radial pressure

Once the radius, lapse, shadow and radial coefficient are fixed,
there is no additional derivative to estimate for the radial
pressure. The formula is continuous at every compatible orbit.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
noncomputable section
open Real Set Orbital Optics

open Filter Topology

def pressureOf (z : Result) :=
  let r := z.1.1
  let w := z.1.2.1
  let a := z.1.2.2
  z.2 * (1+2*(w-r^2*a)/(w*(1-a))) - 1

variable {G : Exterior}

theorem narrow (F : Flash G) : F.shadow < 1 := by
  have e := (G.strict_support G.hp.le F.above).1
  rw [Exterior.line,Exterior.Q,G.photon,sub_self,zero_add] at e
  have v := G.anti G.hp.le (G.hp.trans F.above).le F.above
  have x := G.p_pos.trans F.above
  rw [Flash.shadow,div_lt_one (mul_pos x (sub_pos.mpr v)),Exterior.Q]
  linarith only [e]

theorem relation (F : Flash G) :
    (G.F F.x/G.A G.p-F.x*F.shadow)*G.A G.p =
      (1-F.shadow)*F.x*G.A F.x := by
  have y := G.anti G.hp.le (G.hp.trans F.above).le F.above
  have w := mul_pos (G.p_pos.trans F.above) (sub_pos.mpr y)
  have v : F.shadow*(F.x*(G.A G.p-G.A F.x)) = G.F F.x-F.x*G.A F.x :=
    div_mul_cancel₀ _ w.ne'
  rw [sub_mul,div_mul_cancel₀ _ (G.rising _ G.hp.le).ne']
  linarith only [v]

theorem pressure (U : Factor G) (F : Flash G) :
    pressureOf (conclusion U F) = U.pressure F.o := by
  let w := G.F F.x/G.A G.p
  have a := G.rising _ G.hp.le
  have b : 0 < G.F F.x := lapse_pos (F.inner.trans F.span)
  have c := sub_pos.mpr (narrow F)
  have q : (w-F.x*F.shadow)/(w*(1-F.shadow)) = F.x*G.A F.x/G.F F.x := by
    unfold w
    field_simp
    have z := relation F
    rw [sub_mul,div_mul_cancel₀ _ a.ne'] at z
    linarith only [z]
  change U.D F.o*G.F F.x*(1+2*(w-F.x*F.shadow)/(w*(1-F.shadow)))-1 =
    U.D F.o*(G.F F.x+2*F.x*G.A F.x)-1
  rw [mul_div_assoc,q]
  field_simp

theorem pressure_cont (U : Factor G) (F : Flash G) :
    ContinuousAt pressureOf (conclusion U F) := by
  have a : (conclusion U F).1.2.1 ≠ 0 :=
    (div_pos (lapse_pos (F.inner.trans F.span)) (G.rising _ G.hp.le)).ne'
  have b : 1-(conclusion U F).1.2.2 ≠ 0 := (sub_pos.mpr (narrow F)).ne'
  unfold pressureOf
  fun_prop (disch := exact mul_ne_zero a b)

theorem pressure_halo : pressureOf ((20,160,1/3),401/640) = -77/1280 := by
  norm_num [pressureOf]

theorem more {V : Set Result} {T : Set ℝ} (U : Factor G) (F : Flash G)
    (a : V ∈ 𝓝 (conclusion U F)) (b : T ∈ 𝓝 (U.pressure F.o)) :
    V ∩ pressureOf ⁻¹' T ∈ 𝓝 (conclusion U F) := by
  rw [← pressure] at b
  exact inter_mem a ((pressure_cont U F).preimage_mem_nhds b)

theorem robust_pressure {U : Factor G} {B : Flash G} {I : Type*} {P : I → Pairs} (f : Survey P U)
    {q : Pairs} (b : Recorded q U B 0) (n : mono U) (s : ∀ i, (f.flash i).s = B.s)
    (e : share U B.s B.o < 1) {V : Set Result} {T : Set ℝ}
    (h : V ∈ 𝓝 (conclusion U B)) (k : T ∈ 𝓝 (U.pressure B.o)) :
    ∀ᶠ j in atTop, ∃ (A C : Flash G) (z : Evidence) (ε : ℝ),
      Consistent U A B C j z ∧ 0 < ε ∧
      ∀ y, dist y z < ε → controls (V ∩ pressureOf ⁻¹' T) j y := by
  obtain ⟨i,l,g,u,r,t,m,o,x⟩ := robust f b n s e (more U B h k)
  filter_upwards [x] with j v
  obtain ⟨a,ε,w,c⟩ := v
  exact ⟨_,_,_,ε,a,w,fun y d => (c y d).2⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey.Span
