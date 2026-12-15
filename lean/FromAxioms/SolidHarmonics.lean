import FromAxioms.AngularData
import FromAxioms.HydrogenSpace

/-!
# From harmonic Taylor data to spatial orbitals

Evaluate actual polynomials in three Cartesian coordinates. The shifts
of the coefficient array compute the first and second derivatives.
Evaluation is injective, so the coefficient count gives the dimension
of the angular functions themselves.
-/
namespace FromAxioms.SolidHarmonics
open Schrodinger3 HydrogenSpace AngularData
open scoped ContDiff
noncomputable section

def power (n : ℕ) (x : ℝ) := x^n / n.factorial

def series (l : ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range (l+1), power i x * a i

theorem power_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (power (n+1)) (power n x) x := by
  have h := ((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial : ℝ)
  apply h.congr_deriv
  simp only [power,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem series_deriv (l : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (series (l+1) a) (series l (fun i => a (i+1)) x) x := by
  have h : HasDerivAt
      (fun y => ∑ i ∈ Finset.range (l+1), power (i+1) y * a (i+1))
      (series l (fun i => a (i+1)) x) x :=
    HasDerivAt.fun_sum fun i _ => (power_deriv i x).mul_const _
  have he : series (l+1) a = fun y =>
      (∑ i ∈ Finset.range (l+1), power (i+1) y * a (i+1)) + a 0 := by
    funext y
    rw [series,Finset.sum_range_succ']
    simp [power]
  rw [he]
  exact h.add_const _

theorem series_full (l : ℕ) (a : ℕ → ℝ) (hx : a (l+1) = 0) (x : ℝ) :
    HasDerivAt (series l a) (series l (fun i => a (i+1)) x) x := by
  have he : series l a = series (l+1) a := by
    funext y
    simp only [series,Finset.sum_range_succ _ (l+1),hx,mul_zero,add_zero]
  rw [he]
  exact series_deriv _ _ _

theorem constant_term (l : ℕ) (a : ℕ → ℝ) : series l a 0 = a 0 := by
  rw [series,Finset.sum_range_succ']
  simp [power]

theorem unique (l : ℕ) (a : ℕ → ℝ) (h : ∀ x, series l a x = 0) (i : ℕ) (hi : i ≤ l) :
    a i = 0 := by
  induction l generalizing a i with
  | zero =>
    rw [show i = 0 by omega,← constant_term 0 a,h]
  | succ l ih =>
    cases i with
    | zero => rw [← constant_term (l+1) a,h]
    | succ i =>
      apply ih (fun k => a (k+1)) _ i (by omega)
      intro y
      exact (series_deriv l a y).unique (by rw [show series (l+1) a = _ from funext h]
                                            exact hasDerivAt_const _ _)

def xyz (l : ℕ) (a : Jet) (x y z : ℝ) :=
  series l (fun i => series l (fun j => series l (a i j) z) y) x

def evaluate (l : ℕ) (a : Jet) (x : Space) := xyz l a (x 0) (x 1) (x 2)

theorem expansion (l : ℕ) (a : Jet) (x y z : ℝ) :
    xyz l a x y z =
      ∑ i ∈ Finset.range (l+1), ∑ j ∈ Finset.range (l+1), ∑ k ∈ Finset.range (l+1),
        power i x * (power j y * (power k z * a i j k)) := by
  simp only [xyz,series,Finset.mul_sum]

theorem rotation (l : ℕ) (a : Jet) (x y z : ℝ) :
    xyz l a x y z = xyz l (fun j k i => a i j k) y z x := by
  rw [expansion,expansion,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_comm,mul_assoc]

variable {l : ℕ} {a : Jet}

theorem injective (ha : Homogeneous l a) (h : ∀ x, evaluate l a x = 0) : a = 0 := by
  funext i j k
  by_cases he : i+j+k = l
  · have hz (x y z) : xyz l a x y z = 0 := h !₂[x,y,z]
    have h₁ (y z) := unique l _ (fun x => hz x y z) i (by omega)
    have h₂ (z) := unique l _ (fun y => h₁ y z) j (by omega)
    exact unique l _ h₂ k (by omega)
  · exact ha i j k he

def evalMap (l : ℕ) : space l →ₗ[ℝ] (Space → ℝ) where
  toFun a := evaluate l a.val
  map_add' := by
    intro a b; funext x
    simp [evaluate,xyz,series,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r a; funext x
    simp only [evaluate,expansion,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum,mul_left_comm]

theorem eval_injective (l : ℕ) : Function.Injective (evalMap l) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact Subtype.ext (injective a.property.1 fun x => congrFun ha x)

theorem smooth (l : ℕ) (a : Jet) : ContDiff ℝ ∞ (evaluate l a) := by
  unfold evaluate xyz series power
  fun_prop

theorem homogeneous (ha : Homogeneous l a) (t : ℝ) (x : Space) :
    evaluate l a (t • x) = t^l * evaluate l a x := by
  simp only [evaluate,expansion,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases h : i+j+k = l
  · rw [← h]
    simp only [power,mul_pow,pow_add]
    ring
  · simp [ha _ _ _ h]

def shift (a : Jet) : Fin 3 → Jet :=
  ![fun i j k => a (i+1) j k,fun i j k => a i (j+1) k,fun i j k => a i j (k+1)]

def Truncated (l : ℕ) (a : Jet) := ∀ i j k, l < i+j+k → a i j k = 0

theorem shift_truncated (h : Truncated l a) (d) : Truncated l (shift a d) := by
  intro i j k h'
  fin_cases d <;> simp [shift] <;> apply h <;> omega

theorem dx (h : Truncated l a) (x y z s : ℝ) :
    HasDerivAt (fun t => xyz l a (x+t) y z)
      (xyz l (fun i => a (i+1)) (x+s) y z) s := by
  let A := fun i => series l (fun j => series l (a i j) z) y
  have hh : A (l+1) = 0 := by
    have he (i j) : a (l+1) i j = 0 := h _ _ _ (by omega)
    simp [A,series,he]
  simpa only [one_mul,mul_one,Function.comp_def] using!
    (series_full l A hh (x+s)).comp s ((hasDerivAt_id' s).const_add x)

theorem dy (h : Truncated l a) (x y z s : ℝ) :
    HasDerivAt (fun t => xyz l a x (y+t) z)
      (xyz l (fun i j => a i (j+1)) x (y+s) z) s := by
  have hc : Truncated l (fun i j k => a k i j) := fun i j k he => h _ _ _ (by omega)
  simp only [rotation l a x,rotation l (fun i j => a i (j+1)) x]
  exact dx hc y z x s

theorem dz (h : Truncated l a) (x y z s : ℝ) :
    HasDerivAt (fun t => xyz l a x y (z+t))
      (xyz l (fun i j k => a i j (k+1)) x y (z+s)) s := by
  have hc : Truncated l (fun i j k => a k i j) := fun i j k he => h _ _ _ (by omega)
  simp only [rotation l a x,rotation l (fun i j k => a i j (k+1)) x]
  exact dy hc y z x s

theorem partial_deriv (h : Truncated l a) (x : Space) (d : Fin 3) :
    deriv (along (evaluate l a) x d) = along (evaluate l (shift a d)) x d := by
  funext s
  apply HasDerivAt.deriv
  unfold along
  fin_cases d
  · simpa [along,line,evaluate,axis,shift] using!
      dx h (x 0) (x 1) (x 2) s
  · simpa [along,line,evaluate,axis,shift] using!
      dy h (x 0) (x 1) (x 2) s
  · simpa [along,line,evaluate,axis,shift] using!
      dz h (x 0) (x 1) (x 2) s

theorem laplace (h : Truncated l a) (hh : Harmonic a) (x : Space) :
    (∑ i, D₂ (evaluate l a) x i) = 0 := by
  have he (i) : D₂ (evaluate l a) x i = evaluate l (shift (shift a i) i) x := by
    rw [D₂,partial_deriv h,partial_deriv (shift_truncated h i)]
    simp [along,line]
  simp only [he,Fin.sum_univ_three,evaluate,expansion,← Finset.sum_add_distrib,
    ← mul_add]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => by
      change power _ _ * (power _ _ * (power _ _ *
        (a (i+2) j k + a i (j+2) k + a i j (k+2)))) = 0
      rw [hh]; simp

theorem euler (ha : Homogeneous l a) (x : Space) :
    (∑ i, x i * D (evaluate l a) x i) = l * evaluate l a x := by
  let L := fderiv ℝ (evaluate l a) x
  have hd : HasFDerivAt (evaluate l a) L x :=
    ((smooth l a).differentiable (by simp) x).hasFDerivAt
  have he (i) : D (evaluate l a) x i = L (axis i) := by
    have h0 : HasDerivAt (line x i) (axis i) 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
    have h1 : HasFDerivAt (evaluate l a) L (line x i 0) := by simpa [line] using hd
    exact (h1.comp_hasDerivAt 0 h0).deriv
  have hx : (∑ i, x i • axis i) = x := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three,axis]
  have h1 : HasFDerivAt (evaluate l a) L ((1:ℝ) • x) := by simpa using hd
  have hg : HasDerivAt (fun t : ℝ => evaluate l a (t • x)) (L x) 1 := by
    simpa only [one_smul,Function.comp_def] using!
      h1.comp_hasDerivAt 1 ((hasDerivAt_id' (1:ℝ)).smul_const x)
  have hl : HasDerivAt (fun t : ℝ => evaluate l a (t • x)) (l * evaluate l a x) 1 := by
    simp only [homogeneous ha]
    simpa using (((hasDerivAt_id' (1:ℝ)).pow l).mul_const (evaluate l a x))
  calc
    _ = L (∑ i, x i • axis i) := by simp only [map_sum,map_smul,he,smul_eq_mul]
    _ = _ := by rw [hx]; exact hg.unique hl

theorem solid (a : space l) : Solid l (evalMap l a) := by
  have h := smooth l a.val
  exact ⟨h.continuous,fun x i => h.comp (show ContDiff ℝ ∞ (line x i) by
    unfold line; fun_prop),homogeneous a.property.1,euler a.property.1,
    laplace (fun i j k he => a.property.1 i j k (by omega)) a.property.2⟩

end
end FromAxioms.SolidHarmonics
