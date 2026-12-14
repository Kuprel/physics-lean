import FromAxioms.AdSSymmetry

/-!
# All Killing fields on the vacuum AdS₃ patch

Start with an arbitrary vector field, solve the six Killing equations, and
show that the two remaining functions of one variable are quadratics.
Each quadratic is the projective action of one traceless matrix. The resulting
map from a pair of copies of `sl₂` is injective, and it sends the matrix
bracket to the Lie bracket of the bulk vector fields at vanishing stress.
These are local infinitesimal symmetries. A flow need not preserve the chart globally.
-/

namespace FromAxioms.AdSKilling

open FromAxioms.Curvature FromAxioms.AdSGravity FromAxioms.AdSBoundary
open FromAxioms.AdSSymmetry
open FromAxioms.BTZ (radius reciprocal)
open FromAxioms.AntiDeSitter (coord coord_deriv)

noncomputable section

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℝ A] (δ : Fin 3 → Derivation ℝ A A)
variable (r u : A)

def angular (X : Vec A) : A := X 2 - u * δ 2 (X 0)

/-- The radial and angular equations determine the bulk continuation. -/
theorem radial (H : Chart r u δ) (X : Vec A) (hk : lie δ X (metric r 0 0) = 0) :
    δ 1 (X 0) = 0 ∧ δ 1 (angular δ u X) = 0 ∧
    X = vector δ u 0 (X 0) (angular δ u X) := by
  have hu := H.unit
  have h11 := congrArg (fun g : Mat A => g 1 1) hk
  have h12 := congrArg (fun g : Mat A => g 1 2) hk
  have h22 := congrArg (fun g : Mat A => g 2 2) hk
  simp [lie, Fin.sum_univ_three, metric, BTZ.metric, H.radius] at h11 h12 h22
  have hf : δ 1 (X 0) = 0 := by
    apply (two_unit (A := A)).mul_right_eq_zero.mp
    grind
  have hd : δ 1 (δ 2 (X 0)) = 0 := by rw [H.commute, hf, map_zero]
  refine ⟨hf, ?_, ?_⟩
  · simp [angular, Derivation.leibniz, H.reciprocal, hd]
    grind
  · funext i
    fin_cases i <;> simp [vector, angular, Derivation.leibniz, H.reciprocal]
    apply sub_eq_zero.mp
    apply (two_unit (A := A)).mul_right_eq_zero.mp
    grind

theorem conformal (H : Chart r u δ) (f Y : A) (hf : δ 1 f = 0) (hY : δ 1 Y = 0)
    (hk : lie δ (vector δ u 0 f Y) (metric r 0 0) = 0) :
    Conformal δ f Y := by
  have hu := H.unit
  have hd (g : A) (h : δ 1 g = 0) : δ 1 (δ 2 g) = 0 := by rw [H.commute, h, map_zero]
  have h01 := congrArg (fun g : Mat A => g 0 1) hk
  have h02 := congrArg (fun g : Mat A => g 0 2) hk
  have ht : δ 0 f = δ 2 Y := by
    simp [lie, Fin.sum_univ_three, metric, BTZ.metric, vector, Derivation.leibniz,
      H.radius, H.reciprocal, hf, hd f hf, hd Y hY, hd _ (hd f hf)] at h01
    grind
  have hx : r ^ 2 * (δ 0 Y - δ 2 f) = third (δ 2) f := by
    simp [lie, Fin.sum_univ_three, metric, BTZ.metric, vector, Derivation.leibniz,
      H.reciprocal, H.commute 0 2, ht] at h02
    unfold third
    grind
  refine ⟨hf, hY, ht, ?_⟩
  have he := congrArg (δ 1) hx
  have h0 : δ 1 (δ 0 Y) = 0 := by rw [H.commute, hY, map_zero]
  simp [third, Derivation.leibniz, H.radius, hd f hf, h0, hd _ (hd _ (hd f hf))] at he
  apply sub_eq_zero.mp
  apply (two_unit (A := A)).mul_right_eq_zero.mp
  grind

theorem killing_iff (H : Chart r u δ) (X : Vec A) :
    lie δ X (metric r 0 0) = 0 ↔
    ∃ f Y, Conformal δ f Y ∧ third (δ 2) f = 0 ∧ third (δ 2) Y = 0 ∧
      X = vector δ u 0 f Y := by
  have h : Conserved (0 : A) 0 δ := by simp [Conserved]
  have hev (f Y : A) (hc : Conformal δ f Y) :=
    variation δ r u 0 0 f Y H (map_zero _) (map_zero _) h hc
  constructor
  · intro hk
    obtain ⟨hf, hY, hx⟩ := radial δ r u H X hk
    rw [hx] at hk
    have hc := conformal δ r u H _ _ hf hY hk
    rw [hev _ _ hc] at hk
    refine ⟨_, _, hc, ?_, ?_, hx⟩
    · simpa [changeQ] using congrArg (fun g : Mat A => g 0 2) hk
    · apply (two_unit (A := A)).mul_right_eq_zero.mp
      simpa [changeP] using congrArg (fun g : Mat A => g 0 0) hk
  · rintro ⟨f, Y, hc, hf, hY, rfl⟩
    rw [hev _ _ hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [changeP, changeQ, hf, hY]

end Algebra

/-! ## Each of the two characteristic functions is a quadratic -/

abbrev sl₂ := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
abbrev C := algebraMap ℝ Field

def w (a : ℝ) : Field := coord 0 + a • coord 2

theorem w_deriv (a : ℝ) :
    D 0 (w a) = 1 ∧ D 1 (w a) = 0 ∧ D 2 (w a) = C a := by
  simp [D, w, coord_deriv, C, Algebra.smul_def, Derivation.leibniz]

theorem chiral_deriv {a : ℝ} {f : Field} (h : Chiral a f) : Chiral a (D 0 f) := by
  constructor
  · rw [chart.commute, h.1, map_zero]
  · rw [chart.commute, h.2, Derivation.map_smul]

theorem chiral_constant {a : ℝ} {f : Field} (h : Chiral a f) (hf : D 0 f = 0) :
    ∃ c : ℝ, f = C c := by
  apply smooth_constant
  intro i
  fin_cases i
  · exact hf
  · exact h.1
  · exact h.2.trans (by rw [hf, smul_zero])

theorem chiral_sub {a : ℝ} {f g : Field} (hf : Chiral a f) (hg : Chiral a g) :
    Chiral a (f - g) := by
  simp [Chiral, hf.1, hg.1, hf.2, hg.2, smul_sub]

def quad (a b c e : ℝ) : Field := C b + C c * w a + C e * w a ^ 2

theorem quad_chiral (a b c e : ℝ) : Chiral a (quad a b c e) := by
  obtain ⟨h0, h1, h2⟩ := w_deriv a
  simp [Chiral, quad, Derivation.leibniz, h0, h1, h2, C, Algebra.smul_def]
  ring

theorem d_quad (a b c e : ℝ) :
    D 0 (quad a b c e) = C c + 2 * C e * w a := by
  simp [quad, Derivation.leibniz, (w_deriv a).1, C]
  ring

theorem dd_quad (a b c e : ℝ) :
    D 0 (D 0 (quad a b c e)) = 2 * C e := by
  simp [d_quad, Derivation.leibniz, (w_deriv a).1, C, deriv_two]

def Quadratic (a : ℝ) (f : Field) : Prop := Chiral a f ∧ third (D 0) f = 0

theorem quad_ok (a b c e : ℝ) : Quadratic a (quad a b c e) := by
  refine ⟨quad_chiral _ _ _ _, ?_⟩
  rw [third, dd_quad]
  simp [Derivation.leibniz, deriv_two, C]

theorem is_polynomial {a : ℝ} {f : Field} (h : Quadratic a f) :
    ∃ b c e, f = quad a b c e := by
  obtain ⟨k, hk⟩ := chiral_constant (chiral_deriv (chiral_deriv h.1)) h.2
  have he : 2 * C (k / 2) = C k := by
    rw [← map_ofNat C 2, ← map_mul, mul_div_cancel₀ _ (by norm_num)]
  obtain ⟨c, hc⟩ := chiral_constant
    (chiral_deriv (chiral_sub h.1 (quad_chiral a 0 0 (k / 2)))) (by
      rw [map_sub, map_sub, hk, dd_quad, he, sub_self])
  rw [map_sub, d_quad, map_zero, zero_add] at hc
  obtain ⟨b, hb⟩ := chiral_constant (chiral_sub h.1 (quad_chiral a 0 c (k / 2))) (by
    rw [map_sub, d_quad, ← hc]
    abel)
  refine ⟨b, c, k / 2, ?_⟩
  unfold quad at hb ⊢
  rw [map_zero, zero_add] at hb
  rw [← hb]
  abel

/-- Infinitesimal projective action with sign chosen for the vector field bracket. -/
def projective (a : ℝ) (M : sl₂) := quad a (-(M.val 0 1)) (-2 * M.val 0 0) (M.val 1 0)

theorem projective_onto {a : ℝ} {f : Field} (h : Quadratic a f) :
    ∃ M : sl₂, projective a M = f := by
  obtain ⟨b, c, e, rfl⟩ := is_polynomial h
  let M : sl₂ := ⟨!![-c / 2, -b; e, c / 2], by
    change Matrix.trace !![-c / 2, -b; e, c / 2] = (0 : ℝ)
    simp [Matrix.trace, Fin.sum_univ_two]
    ring⟩
  refine ⟨M, ?_⟩
  simp [projective, M]
  ring_nf

/-! ## Coefficients, injectivity and the matrix bracket -/

/-- Bracket of two coefficient functions along the time direction. -/
def flowBracket (f g : Field) : Field := f * D 0 g - g * D 0 f

theorem quad_coeffs {a b c e b' c' e' : ℝ}
    (h : quad a b c e = quad a b' c' e') : b = b' ∧ c = c' ∧ e = e' := by
  have hinj : Function.Injective C := (algebraMap ℝ Field).injective
  have he : e = e' := by
    have hd := congrArg (fun g : Field => D 0 (D 0 g)) h
    simp only [dd_quad] at hd
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    apply hinj
    simpa [C, map_mul, map_ofNat] using hd
  have hc : c = c' := by
    have hd := congrArg (D 0) h
    rw [d_quad, d_quad, he] at hd
    exact hinj (add_right_cancel hd)
  have hb : b = b' := by
    rw [quad, quad, hc, he] at h
    exact hinj (add_right_cancel (add_right_cancel h))
  exact ⟨hb, hc, he⟩

theorem projective_injective (a : ℝ) : Function.Injective (projective a) := by
  intro M N h
  obtain ⟨hb, hc, he⟩ := quad_coeffs (by simpa [projective] using h)
  have hM : Matrix.trace M.val = 0 := M.property
  have hN : Matrix.trace N.val = 0 := N.property
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hM hN
  have h00 : M.val 0 0 = N.val 0 0 := by linarith
  have h01 : M.val 0 1 = N.val 0 1 := by linarith
  have h11 : M.val 1 1 = N.val 1 1 := by linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, he, h11]

theorem d_projective (a : ℝ) (M : sl₂) :
    D 0 (projective a M) = C (-2 * M.val 0 0) + 2 * C (M.val 1 0) * w a := by
  simp [projective, d_quad]

/-- The sign in `projective` makes differentiation along `w` the matrix bracket. -/
theorem trace_diag (M : sl₂) : M.val 1 1 = -M.val 0 0 := by
  have h : Matrix.trace M.val = 0 := M.property
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
  linarith

theorem projective_bracket (a : ℝ) (M N : sl₂) :
    flowBracket (projective a M) (projective a N) = projective a ⁅M, N⁆ := by
  rw [flowBracket]
  simp only [d_projective]
  rw [projective, projective, projective, LieAlgebra.SpecialLinear.sl_bracket]
  simp only [quad, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    map_neg, map_add, map_sub, map_mul, map_ofNat, C, trace_diag M, trace_diag N]
  ring

/-! ## From a conformal pair to two chiral quadratics -/

theorem conformal_chiral (f Y : Field) :
    AdSSymmetry.Conformal D f Y ↔ Chiral 1 (f + Y) ∧ Chiral (-1) (f - Y) := by
  simpa only [AdSSymmetry.Conformal] using chiral_pair f Y

theorem third_exchange {f Y : Field} (hc : Conformal D f Y) :
    third (D 0) f = third (D 2) Y ∧ third (D 0) Y = third (D 2) f := by
  obtain ⟨_, _, ht, hx⟩ := hc
  have hd := chart.commute
  constructor
  · rw [third, ht, hd 0 2, hx, hd 0 2, hd 0 2, ht]
    rfl
  · rw [third, hx, hd 0 2, ht, hd 0 2, hd 0 2, hx]
    rfl

theorem killing_quadratic (X : Vec Field) :
    lie D X (metric radius 0 0) = 0 ↔
      ∃ l r : Field, Quadratic 1 l ∧ Quadratic (-1) r ∧
        X = vector D reciprocal 0
          ((1 / 2 : ℝ) • (l + r)) ((1 / 2 : ℝ) • (l - r)) := by
  constructor
  · intro hk
    obtain ⟨f, Y, hc, hf, hY, hx⟩ := (killing_iff D radius reciprocal chart X).mp hk
    have hc' := (conformal_chiral f Y).mp hc
    have hex := third_exchange hc
    simp only [third] at hex hf hY
    refine ⟨f + Y, f - Y, ⟨hc'.1, ?_⟩, ⟨hc'.2, ?_⟩, ?_⟩
    · simp [third, map_add, hex.1, hex.2, hf, hY]
    · simp [third, map_sub, hex.1, hex.2, hf, hY]
    · rw [hx]
      exact congr_arg₂ (vector D reciprocal 0)
        (by module : f = (1 / 2 : ℝ) • ((f + Y) + (f - Y)))
        (by module : Y = (1 / 2 : ℝ) • ((f + Y) - (f - Y)))
  · rintro ⟨l, r, hl, hr, rfl⟩
    let f := (1 / 2 : ℝ) • (l + r)
    let Y := (1 / 2 : ℝ) • (l - r)
    have hadd : f + Y = l := by
      simp only [f, Y]
      module
    have hsub : f - Y = r := by
      simp only [f, Y]
      module
    have hc : Conformal D f Y := by
      rw [conformal_chiral, hadd, hsub]
      exact ⟨hl.1, hr.1⟩
    have hf0 : third (D 0) f = 0 := by
      rw [third]
      simp only [f, Derivation.map_smul, Derivation.map_add]
      rw [← third, hl.2, ← third, hr.2]
      simp
    have hY0 : third (D 0) Y = 0 := by
      rw [third]
      simp only [Y, Derivation.map_smul, Derivation.map_sub]
      rw [← third, hl.2, ← third, hr.2]
      simp
    have hex := third_exchange hc
    apply (killing_iff D radius reciprocal chart _).mpr
    refine ⟨f, Y, hc, ?_, ?_, rfl⟩
    · rw [← hex.2]
      exact hY0
    · rw [← hex.1]
      exact hf0

/-! ## Bulk vector fields at vanishing stress -/

/-- The third time derivative has to vanish. Otherwise the radial component of a
bracket leaves the family `vector` at `Q = 0`. -/
theorem vector_bracket {A : Type*} [CommRing A] [Algebra ℝ A]
    {δ : Fin 3 → Derivation ℝ A A} {r u : A} (H : Chart r u δ) {f Y f' Y' : A}
    (hc : Conformal δ f Y) (hc' : Conformal δ f' Y')
    (hf : third (δ 0) f = 0) (hY : third (δ 0) Y = 0)
    (hf' : third (δ 0) f' = 0) (hY' : third (δ 0) Y' = 0) :
    bracket δ (vector δ u 0 f Y) (vector δ u 0 f' Y') =
      vector δ u 0
        (f * δ 0 f' - f' * δ 0 f + Y * δ 2 f' - Y' * δ 2 f)
        (f * δ 2 f' - f' * δ 2 f + Y * δ 0 f' - Y' * δ 0 f) := by
  obtain ⟨hf1, hY1, ht, hx⟩ := hc
  obtain ⟨hf1', hY1', ht', hx'⟩ := hc'
  simp only [third] at hf hY hf' hY'
  have h20 (g : A) : δ 2 (δ 0 g) = δ 0 (δ 2 g) := H.commute 2 0 g
  have h10 (g : A) : δ 1 (δ 0 g) = δ 0 (δ 1 g) := H.commute 1 0 g
  have hx2 : δ 2 f = δ 0 Y := hx.symm
  have ht2 : δ 2 Y = δ 0 f := ht.symm
  have hx2' : δ 2 f' = δ 0 Y' := hx'.symm
  have ht2' : δ 2 Y' = δ 0 f' := ht'.symm
  ext i
  fin_cases i <;>
    simp [bracket, vector, Fin.sum_univ_three, Derivation.leibniz, H.reciprocal,
      hf1, hY1, hf1', hY1', hx2, ht2, hx2', ht2', h20, h10, hf, hY, hf', hY'] <;>
    grind

theorem projective_quadratic (a : ℝ) (M : sl₂) : Quadratic a (projective a M) := by
  simpa [projective] using quad_ok a (-(M.val 0 1)) (-2 * M.val 0 0) (M.val 1 0)

/-- Lift of one matrix from each chiral copy. The factor one half rebuilds `f` and `Y`. -/
def killingVector (M N : sl₂) : Vec Field :=
  vector D reciprocal 0
    ((1 / 2 : ℝ) • (projective 1 M + projective (-1) N))
    ((1 / 2 : ℝ) • (projective 1 M - projective (-1) N))

theorem killing_sl (X : Vec Field) :
    lie D X (metric radius 0 0) = 0 ↔ ∃ M N : sl₂, X = killingVector M N := by
  rw [killing_quadratic]
  constructor
  · rintro ⟨l, r, hl, hr, hx⟩
    obtain ⟨M, hM⟩ := projective_onto hl
    obtain ⟨N, hN⟩ := projective_onto hr
    refine ⟨M, N, ?_⟩
    simpa [killingVector, hM, hN] using hx
  · rintro ⟨M, N, rfl⟩
    exact ⟨projective 1 M, projective (-1) N, projective_quadratic _ _,
      projective_quadratic _ _, rfl⟩

theorem killingVector_time (M N : sl₂) :
    killingVector M N 0 =
      (1 / 2 : ℝ) • (projective 1 M + projective (-1) N) := by
  simp [killingVector, vector]

theorem killingVector_angle (M N : sl₂) :
    angular D reciprocal (killingVector M N) =
      (1 / 2 : ℝ) • (projective 1 M - projective (-1) N) := by
  simp [angular, killingVector, vector]

theorem half_injective {x y : Field}
    (h : (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • y) : x = y := by
  apply_fun ((2 : ℝ) • ·) at h
  simpa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using h

theorem killingVector_unique (M N P Q : sl₂) (h : killingVector M N = killingVector P Q) :
    M = P ∧ N = Q := by
  have hsum := half_injective (by
    simpa only [killingVector_time] using congrFun h 0)
  have hdiff := half_injective (by
    simpa only [killingVector_angle] using congrArg (angular D reciprocal) h)
  have hl : projective 1 M = projective 1 P := by
    have h2 : (2 : ℝ) • projective 1 M = (2 : ℝ) • projective 1 P := by
      convert congrArg₂ (· + ·) hsum hdiff using 1 <;> module
    apply_fun ((1 / 2 : ℝ) • ·) at h2
    simpa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h2
  have hr : projective (-1) N = projective (-1) Q := by
    have h2 : (2 : ℝ) • projective (-1) N = (2 : ℝ) • projective (-1) Q := by
      convert congrArg₂ (· - ·) hsum hdiff using 1 <;> module
    apply_fun ((1 / 2 : ℝ) • ·) at h2
    simpa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h2
  exact ⟨projective_injective 1 hl, projective_injective (-1) hr⟩

theorem chiral_flow {l r l' r' : Field}
    (hl : Chiral 1 l) (hr : Chiral (-1) r)
    (hl' : Chiral 1 l') (hr' : Chiral (-1) r') :
    let f := (1 / 2 : ℝ) • (l + r)
    let Y := (1 / 2 : ℝ) • (l - r)
    let f' := (1 / 2 : ℝ) • (l' + r')
    let Y' := (1 / 2 : ℝ) • (l' - r')
    (f * D 0 f' - f' * D 0 f + Y * D 2 f' - Y' * D 2 f =
        (1 / 2 : ℝ) • (flowBracket l l' + flowBracket r r')) ∧
    (f * D 2 f' - f' * D 2 f + Y * D 0 f' - Y' * D 0 f =
        (1 / 2 : ℝ) • (flowBracket l l' - flowBracket r r')) := by
  intro f Y f' Y'
  dsimp only [f, Y, f', Y']
  have h2l : D 2 l = D 0 l := by simpa [one_smul] using hl.2
  have h2r : D 2 r = -(D 0 r) := by simpa [neg_one_smul] using hr.2
  have h2l' : D 2 l' = D 0 l' := by simpa [one_smul] using hl'.2
  have h2r' : D 2 r' = -(D 0 r') := by simpa [neg_one_smul] using hr'.2
  have push (δ : Derivation ℝ Field Field) (c : ℝ) (x y : Field) :
      δ (c • (x + y)) = c • δ x + c • δ y := by
    rw [Derivation.map_smul, map_add, smul_add]
  rw [flowBracket, flowBracket]
  repeat rw [push (D 0)]
  repeat rw [push (D 2)]
  simp only [h2l, h2r, h2l', h2r', Algebra.smul_def]
  have pull (x y : Field) :
      (C (1 / 2) * x) * (C (1 / 2) * y) = C (1 / 4) * (x * y) := by
    have hqq : C (1 / 2) * C (1 / 2) = C (1 / 4) := by
      rw [← map_mul]
      exact congrArg C (by norm_num)
    calc
      (C (1 / 2) * x) * (C (1 / 2) * y)
          = (C (1 / 2) * C (1 / 2)) * (x * y) := by ring
      _ = C (1 / 4) * (x * y) := by rw [hqq]
  have htwo : C (1 / 2) = (2 : Field) * C (1 / 4) := by
    rw [show (2 : Field) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    exact congrArg C (by norm_num)
  constructor <;> (
    simp only [mul_add, add_mul, mul_sub, sub_mul, pull]
    simp only [htwo]
    ring)

/-- Each chiral copy preserves its bracket, and the two copies commute. -/
theorem killingVector_bracket (M N P Q : sl₂) :
    bracket D (killingVector M N) (killingVector P Q) =
      killingVector ⁅M, P⁆ ⁅N, Q⁆ := by
  have hl := projective_quadratic 1 M
  have hr := projective_quadratic (-1) N
  have hl' := projective_quadratic 1 P
  have hr' := projective_quadratic (-1) Q
  let l := projective 1 M
  let r := projective (-1) N
  let l' := projective 1 P
  let r' := projective (-1) Q
  let f := (1 / 2 : ℝ) • (l + r)
  let Y := (1 / 2 : ℝ) • (l - r)
  let f' := (1 / 2 : ℝ) • (l' + r')
  let Y' := (1 / 2 : ℝ) • (l' - r')
  have hadd : f + Y = l := by
    simp only [f, Y]
    module
  have hsub : f - Y = r := by
    simp only [f, Y]
    module
  have hadd' : f' + Y' = l' := by
    simp only [f', Y']
    module
  have hsub' : f' - Y' = r' := by
    simp only [f', Y']
    module
  have hc : Conformal D f Y := by
    rw [conformal_chiral, hadd, hsub]
    exact ⟨hl.1, hr.1⟩
  have hc' : Conformal D f' Y' := by
    rw [conformal_chiral, hadd', hsub']
    exact ⟨hl'.1, hr'.1⟩
  have hf0 : third (D 0) f = 0 := by
    rw [third]
    simp only [f, Derivation.map_smul, Derivation.map_add]
    rw [← third, hl.2, ← third, hr.2]
    simp
  have hY0 : third (D 0) Y = 0 := by
    rw [third]
    simp only [Y, Derivation.map_smul, Derivation.map_sub]
    rw [← third, hl.2, ← third, hr.2]
    simp
  have hf0' : third (D 0) f' = 0 := by
    rw [third]
    simp only [f', Derivation.map_smul, Derivation.map_add]
    rw [← third, hl'.2, ← third, hr'.2]
    simp
  have hY0' : third (D 0) Y' = 0 := by
    rw [third]
    simp only [Y', Derivation.map_smul, Derivation.map_sub]
    rw [← third, hl'.2, ← third, hr'.2]
    simp
  have hv := vector_bracket chart hc hc' hf0 hY0 hf0' hY0'
  have hflow := chiral_flow hl.1 hr.1 hl'.1 hr'.1
  rw [projective_bracket, projective_bracket] at hflow
  simp only [killingVector, l, r, l', r', f, Y, f', Y'] at hv ⊢
  rw [hv, hflow.1, hflow.2]

end

end FromAxioms.AdSKilling
