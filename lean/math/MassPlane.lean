import math.MassBlocks

/-!
# An unobservable continuous mixing coordinate

In any degenerate row pair, concentrate a column into its first
entry. A further real rotation sweeps the full circle with that
same two-row norm, without changing the mass terms.
-/
namespace Theory.MassBlocks
noncomputable section
open Matrix YukawaSpectrum
open scoped ComplexConjugate
variable {n : ℕ} {m d : Fin n → ℝ} {i j : Fin n} {a b : ℂ}

def plane (i j : Fin n) (a b : ℂ) : Mat n :=
  1 + single i i (a-1) + single i j b + single j i (-star b) + single j j (star a-1)

theorem first (h : i ≠ j) (a b : ℂ) (V : Mat n) (k : Fin n) :
    (plane i j a b * V) i k = a*V i k + b*V j k := by
  simp [plane,Matrix.add_mul,h]
  ring

theorem second (h : i ≠ j) (a b : ℂ) (V : Mat n) (k : Fin n) :
    (plane i j a b * V) j k = -(star b)*V i k + star a*V j k := by
  simp [plane,Matrix.add_mul,h.symm]
  ring

theorem other {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (a b : ℂ)
    (V : Mat n) (l : Fin n) : (plane i j a b * V) k l = V k l := by
  simp [plane,Matrix.add_mul,hi,hj]

theorem plane_unit (h : i ≠ j) (u : a*star a + b*star b = 1) :
    (plane i j a b)ᴴ * plane i j a b = 1 := by
  rw [Complex.star_def] at u
  apply mul_eq_one_comm.mp
  ext k l
  rcases eq_or_ne k i with rfl | ki
  · rw [first h]
    rcases eq_or_ne l k with rfl | lk
    · simp [plane,h,h.symm]
      linear_combination u
    rcases eq_or_ne l j with rfl | lj
    · simp [plane,h,h.symm]
      ring
    simp [plane,h,h.symm,lk,lk.symm,lj,lj.symm]
  rcases eq_or_ne k j with rfl | kj
  · rw [second h]
    rcases eq_or_ne l i with rfl | li
    · simp [plane,h,h.symm]
      ring
    rcases eq_or_ne l k with rfl | lk
    · simp [plane,h,h.symm]
      linear_combination u
    simp [plane,h,h.symm,li,li.symm,lk,lk.symm]
  rw [other ki kj,conjTranspose_apply]
  simp [plane,ki.symm,kj.symm,Matrix.one_apply,eq_comm]

theorem plane_rotation (h : i ≠ j) (he : m i = m j) (u : a*star a + b*star b = 1) :
    Rotation m (plane i j a b) := by
  refine ⟨plane_unit h u,?_⟩
  intro k l hkl
  have ne := ne_of_apply_ne m hkl
  have h₁ : ¬(i = k ∧ j = l) := by rintro ⟨rfl,rfl⟩; contradiction
  have h₂ : ¬(j = k ∧ i = l) := by rintro ⟨rfl,rfl⟩; exact hkl he.symm
  simp only [plane,Matrix.add_apply,one_apply_ne ne,Matrix.single_apply,ite_eq_right h₁,ite_eq_right h₂]
  split_ifs <;> grind

def radius (x y : ℂ) := Real.sqrt (‖x‖^2 + ‖y‖^2)

theorem radius_sq (x y : ℂ) : radius x y ^ 2 = ‖x‖^2 + ‖y‖^2 :=
  Real.sq_sqrt (by positivity)

theorem align_pair (x y : ℂ) : ∃ a b : ℂ, a*star a + b*star b = 1 ∧
    a*x + b*y = (radius x y : ℂ) ∧ -(star b)*x + star a*y = 0 := by
  by_cases hr : radius x y = 0
  · have e := radius_sq x y
    rw [hr] at e
    have hx : x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y‖])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x‖])
    exact ⟨1,0,by rw [hr,hx,hy]; simp⟩
  let r := (radius x y : ℂ)
  have hn : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have e : conj x * x + conj y * y = r^2 := by
    rw [mul_comm (conj x),mul_comm (conj y),Complex.mul_conj,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← Complex.ofReal_add,
      ← radius_sq,Complex.ofReal_pow]
  have hs : star r = r := Complex.conj_ofReal _
  refine ⟨conj x / r,conj y / r,?_,?_,?_⟩
  · rw [star_div₀,star_div₀,hs,Complex.star_def,starRingEnd_self_apply,
      starRingEnd_self_apply,div_mul_div_comm,div_mul_div_comm,← add_div,e,sq]
    exact div_self (mul_ne_zero hn hn)
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,e,sq,mul_div_cancel_right₀ _ hn]
  · rw [star_div₀,star_div₀,hs,Complex.star_def,starRingEnd_self_apply,
      starRingEnd_self_apply]
    ring

theorem sweep (h : i ≠ j) (he : m i = m j) (V : Mat n) (k : Fin n) (t : ℝ) :
    ∃ W, Equivalent m d V W ∧ W i k = ((Real.cos t * radius (V i k) (V j k) : ℝ) : ℂ) ∧
      W j k = ((Real.sin t * radius (V i k) (V j k) : ℝ) : ℂ) := by
  obtain ⟨a,b,hu,hx,hy⟩ := align_pair (V i k) (V j k)
  let G := plane i j a b
  let R := plane i j (Real.cos t) (-Real.sin t)
  have hr : Rotation m R := by
    apply plane_rotation h he
    simp only [star_neg,Complex.star_def,Complex.conj_ofReal,← sq,neg_sq]
    exact_mod_cast Real.cos_sq_add_sin_sq t
  refine ⟨R * (G * V),⟨R*G,1,hr.mul (plane_rotation h he hu),Rotation.identity,
    by rw [Matrix.mul_one,Matrix.mul_assoc]⟩,?_,?_⟩
  · rw [show R = _ from rfl,first h,show G = _ from rfl,first h,second h,hx,hy]
    simp
  · rw [show R = _ from rfl,second h,show G = _ from rfl,first h,second h,hx,hy]
    simp only [star_neg,Complex.star_def,Complex.conj_ofReal,neg_neg,mul_zero,add_zero,
      Complex.ofReal_mul]

end
end Theory.MassBlocks
