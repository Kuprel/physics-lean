import math.WeakFrames

/-!
# Reducing a momentum and a timelike vector to one plane

Boost to the rest frame of the input vector. A spatial reflection then
aligns the spatial part of the momentum with the first axis. This
reduction puts no restriction on the momentum, even on the light cone.
-/
namespace Theory.WeakField
noncomputable section
open Matrix Forces VariationalResponse

def reflection (u : Vec) : Frame :=
  of fun i j => (if i = j then 1 else 0) - u i * (2 * sgn j * u j / ksq u)

theorem reflect_frame (u : Vec) (hu : ksq u ≠ 0) : Wigner.IsFrame (reflection u) := by
  have hd : Gauge.metric = diagonal sgn := by
    ext i j
    rw [← eta_eq, diagonal_apply, eta]
  ext i j
  let v := fun l => 2 * sgn l * u l / ksq u
  have he (p : Fin 4) :
      (reflection u) p i * sgn p * (reflection u) p j =
      (if p = i then sgn p * (if p = j then 1 else 0) else 0) -
      (if p = i then sgn p * u p * v j else 0) -
      (if p = j then sgn p * u p * v i else 0) + sgn p * u p * u p * (v i * v j) := by
    simp only [reflection, of_apply, v]
    split_ifs <;> ring
  rw [hd, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← ksq.eq_def]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diagonal_apply, mul_ite, mul_one,
    mul_zero]
  unfold v
  field_simp
  ring

theorem reflect_apply (u x : Vec) (i : Fin 4) :
    (reflection u *ᵥ x) i = x i - u i * (2 * kdot u x / ksq u) := by
  simp only [mulVec, dotProduct, reflection, of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, kdot,
    Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Two vectors of the same time component and interval are related by
a spatial isometry, including when the spatial radius is zero. -/
theorem spatial_match (k w : Vec) (ht : w 0 = k 0) (hq : ksq w = ksq k) :
    ∃ R : Frame, Wigner.IsFrame R ∧ R *ᵥ time = time ∧
      (∀ p, (R *ᵥ p) 0 = p 0) ∧ R *ᵥ w = k := by
  let u := w - k
  have hu : u 0 = 0 := sub_eq_zero.mpr ht
  by_cases hz : ksq u = 0
  · have eq : u = 0 := by
      rw [ksq_eq] at hz
      apply funext
      refine forall_fin4 hu ?_ ?_ ?_ <;> simp only [Pi.zero_apply] <;>
        nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
    exact ⟨1, Wigner.isFrame_one, one_mulVec _, fun _ => by rw [one_mulVec], by rw [one_mulVec]; exact sub_eq_zero.mp eq⟩
  have he : 2 * kdot u w = ksq u := by
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.mpr hq)
    simp only [u, ksq, kdot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨reflection u, reflect_frame u hz, ?_, ?_, ?_⟩
  · have h : kdot u time = 0 := by
      simp [time, plane, kdot, Fin.sum_univ_four, hu, vec4_2, vec4_3]
    funext i
    simp [reflect_apply, h]
  · intro p
    rw [reflect_apply,hu,zero_mul,sub_zero]
  · funext i
    rw [reflect_apply, he, div_self hz, mul_one]
    exact sub_sub_cancel _ _

theorem align (k : Vec) : ∃ (R : Frame) (t s : ℝ),
    Wigner.IsFrame R ∧ R *ᵥ time = time ∧ R *ᵥ plane t s = k := by
  let r := Real.sqrt (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)
  let w := plane (k 0) r
  have hq : ksq w = ksq k := by
    have hr : r ^ 2 = _ := Real.sq_sqrt (by positivity : 0 ≤ k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)
    simp [w, plane, ksq_eq, vec4_2, vec4_3]
    linarith
  obtain ⟨R,h,t,_,e⟩ := spatial_match k w rfl hq
  exact ⟨R,k 0,r,h,t,e⟩

/-- Every future timelike input and arbitrary momentum are the image of
a rest input and an axial momentum under the same frame change. -/
theorem pair_frame (k x : Vec) (hx : Wigner.interval x < 0) (hp : 0 < x 0) :
    ∃ (L : Frame) (t s m : ℝ), Wigner.IsFrame L ∧ L *ᵥ plane t s = k ∧
      L *ᵥ (m • time) = x := by
  let m := Real.sqrt (-Wigner.interval x)
  have hm : 0 < m := Real.sqrt_pos.mpr (neg_pos.mpr hx)
  have hx' : Wigner.interval x = -m ^ 2 := by
    rw [show m^2 = -Wigner.interval x from Real.sq_sqrt (neg_pos.mpr hx).le, neg_neg]
  let B := Wigner.boost m x
  have hb : Wigner.IsFrame B := Wigner.boost_isFrame hm hx' hp
  obtain ⟨R,t,s,hr,h0,hk⟩ := align (Wigner.frameInv B *ᵥ k)
  refine ⟨B * R, t, s, m, hb.mul hr, ?_, ?_⟩
  · rw [← mulVec_mulVec, hk, mulVec_mulVec, hb.mul_inv, one_mulVec]
  · rw [← mulVec_mulVec, mulVec_smul, h0]
    have he : m • time = ![m,0,0,0] := by
      funext i
      fin_cases i <;> simp [time, plane, vec4_2, vec4_3]
    rw [he, Wigner.boost_rest hm.ne']

end
end Theory.WeakField
