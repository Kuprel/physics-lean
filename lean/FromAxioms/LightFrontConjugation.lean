import FromAxioms.LightFrontLift
import FromAxioms.LightFrontBoost

/-!
# Tensor products and complex conjugation

Pointwise conjugation respects products. Two bounded conjugate-linear
maps agree on the full space once they agree on products.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open CyclicIsometry

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]

theorem star_sum (x y : Waves X) : star (x+y) = star x + star y := by
  apply Lp.ext
  filter_upwards [star_ae x,star_ae y,star_ae (x+y),Lp.coeFn_add x y,
    Lp.coeFn_add (star x) (star y)] with p a b c d e
  simp only [c,d,e,a,b,Pi.add_apply,map_add]

theorem star_mul (c : ℂ) (x : Waves X) : star (c • x) = conj c • star x := by
  apply Lp.ext
  filter_upwards [star_ae x,star_ae (c • x),Lp.coeFn_smul c x,
    Lp.coeFn_smul (conj c) (star x)] with p a b d e
  simp only [a,b,d,e,Pi.smul_apply,smul_eq_mul,map_mul]

theorem star_nil : star (0 : Waves X) = 0 := by
  simpa using star_diff (0 : Waves X) 0

theorem star_tensor (a : Waves X) (b : Waves Y) :
    star (tensor a b) = tensor (star a) (star b) := by
  apply Lp.ext
  filter_upwards [star_ae (tensor a b),tensor_ae a b,tensor_ae (star a) (star b),
    first_ae (Y:=Y) (star_ae a),second_ae (X:=X) (star_ae b)] with p i j k u v
  rw [i,j,k,u,v,map_mul]

variable [TopologicalSpace.SeparableSpace (Waves Y)]

theorem conjugate_ext (A B : Waves (X × Y) →ₗᵢ[ℂ] Waves (X × Y))
    (h : ∀ a b, star (A (tensor a b)) = B (star (tensor a b)))
    (x : Waves (X × Y)) : star (A x) = B (star x) := by
  let S : Submodule ℂ (Waves (X × Y)) := {
    carrier := {w | star (A w) = B (star w)}
    zero_mem' := by simp [star_nil]
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_setOf_eq,map_add,star_sum] at *
      rw [ha,hb]
    smul_mem' := by
      intro c a ha
      simp only [Set.mem_setOf_eq,map_smul,star_mul] at *
      rw [ha] }
  have e := full tensor_total (S:=S)
    (isClosed_eq (star_cont.comp A.continuous) (B.continuous.comp star_cont))
    (fun i => h i.1 i.2)
  exact show x ∈ S from e.symm ▸ Submodule.mem_top

end
end FromAxioms.LightFront
