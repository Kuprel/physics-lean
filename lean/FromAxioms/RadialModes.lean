import FromAxioms.FiniteGap

/-!
# Solving the radial static equation of a finite stable field

Write U for radius times the potential. The exterior equation is
U'' = B U. Its force numerator is U - r U'. There is no boundary
condition at infinity here. Both growing and decaying solutions are
kept. A zero mode has constant force numerator even with nonzero slope.
-/
namespace FromAxioms.RadialModes
open Set FiniteGap
noncomputable section

theorem constant {F : ℝ → ℝ} (h : ∀ r, 0 ≤ r → HasDerivAt F 0 r)
    (r : ℝ) (hr : 0 ≤ r) : F r = F 0 := by
  apply (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := F) _ _ hr (Set.self_mem_Ici)
  · exact fun t ht => (h t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(h t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ t ht)]
    ext
    simp

def shape (m r : ℝ) := (1 + m*r) * Real.exp (-m*r)

theorem factor {f d : ℝ → ℝ} {m : ℝ}
    (h : ∀ r, 0 ≤ r → HasDerivAt f (d r) r)
    (j : ∀ r, 0 ≤ r → HasDerivAt d (m^2*f r) r)
    (r : ℝ) (hr : 0 ≤ r) :
    d r - m*f r = (d 0 - m*f 0) * Real.exp (-m*r) := by
  have H : ∀ t, 0 ≤ t → HasDerivAt (fun x => (d x-m*f x)*Real.exp (m*x)) 0 t := by
    intro t ht
    convert ((j t ht).sub ((h t ht).const_mul m)).mul
      (((hasDerivAt_id' t).const_mul m).exp) using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  have eq := constant H r hr
  simp only [mul_zero,Real.exp_zero,mul_one] at eq
  rw [← eq,mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]

def out (m x y : ℝ) := if m = 0 then x else (m*x-y)/(2*m)
def incoming (m x y : ℝ) := if m = 0 then 0 else (m*x+y)/(2*m)

theorem solution {f d : ℝ → ℝ} {m : ℝ}
    (h : ∀ r, 0 ≤ r → HasDerivAt f (d r) r)
    (j : ∀ r, 0 ≤ r → HasDerivAt d (m^2*f r) r)
    (r : ℝ) (hr : 0 ≤ r) :
    f r - r*d r =
      out m (f 0) (d 0) * shape m r + incoming m (f 0) (d 0) * shape (-m) r := by
  by_cases hm : m = 0
  · subst m
    have H : ∀ t, 0 ≤ t → HasDerivAt (fun x => f x - x*d x) 0 t := by
      intro t ht
      convert (h t ht).sub ((hasDerivAt_id' t).mul (j t ht)) using 1 <;> first | rfl | ring
    simpa [out,incoming,shape] using constant H r hr
  have hp := factor h j r hr
  have hn := factor (m := -m) h (by rw [neg_sq]; exact j) r hr
  simp only [out,incoming,if_neg hm,shape,neg_neg] at hp hn ⊢
  field_simp
  rw [neg_mul, mul_comm m r] at hp
  rw [mul_comm m r] at hn
  linear_combination -(1+m*r) * hp + (1-m*r) * hn

section Field
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) (stable : Stable B)

structure Field (B : E →ₗ[ℝ] E) where
  U : ℝ → E
  J : ℝ → E
  slope : ∀ r, 0 ≤ r → HasDerivAt U (J r) r
  equation : ∀ r, 0 ≤ r → HasDerivAt J (B (U r)) r

abbrev Mode (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

def axes := stable.symmetric.eigenvectorBasis (n := Module.finrank ℝ E) rfl
def mass (i : Mode E) := Real.sqrt (stable.symmetric.eigenvalues rfl i)

theorem eigen (i : Mode E) :
    B (axes B stable i) = mass B stable i ^ 2 • axes B stable i := by
  have eq : B (axes B stable i) =
      (stable.symmetric.eigenvalues rfl i) • axes B stable i :=
    stable.symmetric.apply_eigenvectorBasis rfl i
  have h := stable.floor (axes B stable i)
  rw [eq,real_inner_smul_left,real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one,one_pow,mul_one] at h
  rw [eq,mass,Real.sq_sqrt h]

variable (F : Field B) (y : E)

def weight (i : Mode E) :=
  inner ℝ y (axes B stable i) * out (mass B stable i)
    (inner ℝ (axes B stable i) (F.U 0)) (inner ℝ (axes B stable i) (F.J 0))

def growth (i : Mode E) :=
  inner ℝ y (axes B stable i) * incoming (mass B stable i)
    (inner ℝ (axes B stable i) (F.U 0)) (inner ℝ (axes B stable i) (F.J 0))

theorem expansion (r : ℝ) (hr : 0 ≤ r) :
    inner ℝ y (F.U r - r • F.J r) =
      (∑ i, weight B stable F y i * shape (mass B stable i) r) +
      ∑ i, growth B stable F y i * shape (-mass B stable i) r := by
  rw [← (axes B stable).sum_inner_mul_inner,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := axes B stable i
  let f := fun t => inner ℝ v (F.U t)
  let d := fun t => inner ℝ v (F.J t)
  have h (t) (ht : 0 ≤ t) : HasDerivAt f (d t) t := by
    simpa [f,d] using (hasDerivAt_const t v).inner ℝ (F.slope t ht)
  have j (t) (ht : 0 ≤ t) : HasDerivAt d (mass B stable i ^ 2 * f t) t := by
    have e : inner ℝ v (B (F.U t)) = mass B stable i ^ 2 * f t := by
      rw [← stable.symmetric v (F.U t)]
      unfold v f
      rw [eigen,real_inner_smul_left]
    simpa only [inner_zero_left,add_zero,e] using
      (hasDerivAt_const t v).inner ℝ (F.equation t ht)
  rw [inner_sub_right,real_inner_smul_right,solution h j r hr]
  unfold weight growth f d v
  ring

end Field
end
end FromAxioms.RadialModes
