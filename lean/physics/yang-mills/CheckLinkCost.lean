import CheckSmallTurns

/-!
# Quadratic action cost of a one-sided link change

The symmetric second difference of the Wilson price is bounded by
the squared chord of the change. Only the six incident faces enter.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

open scoped Matrix.Norms.Frobenius
open WilsonResampling

theorem price_step (u v : G.El) :
    G.price (v*u) + G.price (v*u⁻¹) ≤ 2*G.price v + G.chord u^2 := by
  let X := G.mat u - 1
  have t : (G.mat v * X * star X).trace.re ≤ ‖X‖^2 := by
    let := Gauge.frobInner G.repDim
    have e := real_inner_le_norm (G.mat v * X) X
    rwa [Gauge.mul_frob_eq _ _ (G.mat_star_mul v),← sq] at e
  have id : G.mat v * X * star X =
      G.mat v - G.mat v * star (G.mat u) - G.mat v * G.mat u + G.mat v := by
    rw [mul_assoc]
    unfold X
    simp only [star_sub,star_one,sub_mul,mul_sub,G.mat_mul_star,mul_one,one_mul]
    abel
  rw [id] at t
  simp only [Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re] at t
  have p : 0 < (G.repDim:ℝ) := by exact_mod_cast G.dimPos
  unfold Gauge.price Gauge.chord
  rw [div_pow,Real.sq_sqrt p.le,G.mat_mul,G.mat_mul,G.mat_inv]
  unfold X at t
  field_simp
  linarith only [t]

theorem price_cycle (u v : G.El) : G.price (u*v) = G.price (v*u) := by
  rw [Gauge.price,Gauge.price,G.mat_mul,G.mat_mul,Matrix.trace_mul_comm]

theorem price_inside (a b u : G.El) :
    G.price (a*(u*b)) + G.price (a*(u⁻¹*b)) ≤ 2*G.price (a*b)+G.chord u^2 := by
  rw [← mul_assoc,← mul_assoc,price_cycle _ b,price_cycle _ b,← mul_assoc,← mul_assoc,
    price_cycle a b]
  exact price_step _ _

def kick (e : Bond c) (u : G.El) : Config G c := mask {e} (fun _ => u)

@[simp] theorem kick_one (e : Bond c) : kick e (1 : G.El) = 1 := by
  ext i
  simp [kick,mask]

@[simp] theorem kick_at (e : Bond c) (u : G.El) : kick e u e = u := by simp [kick,mask]

theorem kick_away {e i : Bond c} (a : i ≠ e) (u : G.El) : kick e u i = 1 := by
  simp [kick,mask,a]

theorem face_support (f : Panel c) : Uses ((squareLinks c).links f) (faceAction G c f) := by
  intro U V h
  apply congrArg G.price
  unfold WilsonLocal.Sides.face
  rw [h (show (squareLinks c).a f ∈ _ from by simp [WilsonLocal.Sides.links]),h (show (squareLinks c).b f ∈ _ from by simp [WilsonLocal.Sides.links]),
    h (show (squareLinks c).c f ∈ _ from by simp [WilsonLocal.Sides.links]),h (show (squareLinks c).d f ∈ _ from by simp [WilsonLocal.Sides.links])]

theorem face_kick (b : 4 ∣ c.val) (f : Panel c) (e : Bond c)
    (U : Config G c) (u : G.El) :
    faceAction G c f (kick e u*U) + faceAction G c f (kick e u⁻¹*U) ≤
      2*faceAction G c f U + if e ∈ (squareLinks c).links f then G.chord u^2 else 0 := by
  split
  next a =>
    obtain ⟨v,w,h|h⟩ := face_haar_form (squareLinks c) f
      (grid_regular _ (face_steps b).2 _) a U
    · have j (z : G.El) : faceAction G c f (kick e z*U) = G.price (v*(z*w)) :=
        congrArg G.price (h (fun _ => z))
      have t := j 1
      rw [kick_one,one_mul,one_mul] at t
      rw [j,j,t]
      exact price_inside v w u
    · have j (z : G.El) : faceAction G c f (kick e z*U) = G.price (v*(z⁻¹*w)) :=
        congrArg G.price (h (fun _ => z))
      have t := j 1
      rw [kick_one,one_mul,inv_one,one_mul] at t
      rw [j,j,t,inv_inv,add_comm]
      exact price_inside v w u
  next a =>
    have j (z : G.El) : faceAction G c f (kick e z*U) = faceAction G c f U := by
      apply face_support f
      intro i h
      have n : i ≠ e := fun y => a (y ▸ h)
      rw [Pi.mul_apply,kick_away n,one_mul]
    rw [j,j,two_mul,add_zero]

theorem energy_sum (U : Config G c) : (∑ f : Panel c, faceAction G c f U) = energy U := by
  simp only [face_eq]
  rfl

theorem symmetric_energy (b : 4 ∣ c.val) (e : Bond c) (U : Config G c) (u : G.El) :
    energy (kick e u*U) + energy (kick e u⁻¹*U) ≤ 2*energy U + 6*G.chord u^2 := by
  have r := Finset.sum_le_sum (s := Finset.univ) (fun f _ => face_kick b f e U u)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,energy_sum,energy_sum,energy_sum] at r
  apply r.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right _ (sq_nonneg _)))
  exact_mod_cast WilsonLocal.six (step (S:=Per c)) e

theorem cheap_direction (b : 4 ∣ c.val) (e : Bond c) (U : Config G c) (u : G.El) :
    ∃ v : G.El, (v = u ∨ v = u⁻¹) ∧ energy (kick e v*U) - energy U ≤ 3*G.chord u^2 := by
  have r := symmetric_energy b e U u
  by_cases q : energy (kick e u*U) - energy U ≤ 3*G.chord u^2
  · exact ⟨u,Or.inl rfl,q⟩
  · exact ⟨u⁻¹,Or.inr rfl,by linarith only [r,q]⟩

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.price_step
#print axioms WilsonPublicCheck.Blocking.face_kick
#print axioms WilsonPublicCheck.Blocking.symmetric_energy
#print axioms WilsonPublicCheck.Blocking.cheap_direction
