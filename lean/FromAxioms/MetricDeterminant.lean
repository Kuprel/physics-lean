import FromAxioms.GravityBulk

/-!
# Computing the volume derivative

Lift each function to its value and its derivative in the dual numbers.
Taking determinants there proves Jacobi's formula for an arbitrary
derivation. The orientation sign is constant, so the same calculation
applies to either signature.
-/
namespace FromAxioms.MetricDeterminant
noncomputable section
open Matrix Curvature CharacteristicForm TrivSqZeroExt
variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (T : Derivation ℝ A A)

def jet : A →+* TrivSqZeroExt A A where
  toFun x := inl x + inr (T x)
  map_zero' := by simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> simp [Derivation.leibniz,MulOpposite.smul_eq_mul_unop]
    ring

theorem jacobi {g q : Block A} (hi : g*q = 1) :
    T g.det = g.det * (q * dMat T g).trace := by
  let f := inlHom A A
  let t := (inr (1 : A) : TrivSqZeroExt A A)
  have ht : t^2 = 0 := by rw [sq]; exact inr_mul_inr A _ _
  have hj : (jet T).mapMatrix g = f.mapMatrix g + t • f.mapMatrix (dMat T g) := by
    refine Matrix.ext fun i j => ?_
    change (inl (g i j) + inr (T (g i j)) : TrivSqZeroExt A A) =
      inl (g i j) + inr (1 : A) * inl (T (g i j))
    rw [mul_comm (inr (1 : A)),inl_mul_inr,smul_eq_mul,mul_one]
  have hf : (jet T).mapMatrix g =
      f.mapMatrix g * (1 + t • f.mapMatrix (q * dMat T g)) := by
    rw [hj,mul_add,Matrix.mul_smul,mul_one,← map_mul,← Matrix.mul_assoc,hi,one_mul]
  have tr (M : Block A) : (f.mapMatrix M).trace = f M.trace := by
    simp [Matrix.trace,RingHom.mapMatrix_apply]
  have he := (jet T).map_det g
  rw [hf,det_mul,← f.map_det,det_one_add_smul,ht,mul_zero,add_zero,tr] at he
  have hs := congrArg TrivSqZeroExt.snd he
  simpa [jet,f,t,MulOpposite.smul_eq_mul_unop] using hs

theorem rate {g q M : Block A} (hi : g*q = 1)
    (hp : dMat T g = Mᵀ * g + g * M) {v : A}
    (hu : IsUnit v) (hv : v^2 = g.det ∨ v^2 = -g.det) : T v = M.trace * v := by
  have hd := jacobi T hi
  rw [hp,mul_add,← Matrix.mul_assoc q g,inverse_left g q hi,one_mul,trace_add,
    ← Matrix.mul_assoc,trace_mul_comm _ g,← Matrix.mul_assoc,hi,one_mul,trace_transpose] at hd
  have hs : T (v^2) = v^2 * (M.trace + M.trace) := by
    rcases hv with hv|hv
    · rw [hv,hd]
    · rw [hv,map_neg,hd,neg_mul]
  rw [sq,Derivation.leibniz,smul_eq_mul] at hs
  apply sub_eq_zero.mp
  apply eq_zero_of_eq_neg
  apply hu.mul_left_cancel
  linear_combination hs

open EulerPair GravityBulk

/-- The variation-direction connection is chosen to preserve the metric.
In the four physical directions use the unique Levi-Civita connection. -/
def lift (D : I → Derivation ℝ A A) (g q : Block A) : I → Block A :=
  Fin.cons ((1/2 : ℝ) • (q * dMat (D 0) g)) (leviCivita (spatial D) g q)

variable {g q : Block A} {D : I → Derivation ℝ A A} {v : A}

theorem parallel (hg : gᵀ = g) (hi : g*q = 1) (i : I) :
    dMat (D i) g = (lift D g q i)ᵀ * g + g * lift D g q i := by
  cases i using Fin.cases with
  | zero =>
    rw [lift,Fin.cons_zero,transpose_smul,transpose_mul,← dMat_transpose,hg,
      inverse_symm g q hg hi,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc _ q,
      inverse_left g q hi,Matrix.mul_one,← Matrix.mul_assoc,hi,Matrix.one_mul,← add_smul]
    norm_num
  | succ i => exact leviCivita_compatible (spatial D) g q hg hi i

theorem family (hd : Commuting D) (hg : gᵀ = g) (hi : g*q = 1)
    (hu : IsUnit v) (hv : v^2 = g.det ∨ v^2 = -g.det) :
    MetricFamily D (lift D g q) q g v :=
  ⟨hd,hg,hi,parallel hg hi,fun i => rate (D i) hi (parallel hg hi i) hu hv⟩

theorem torsion (D : I → Derivation ℝ A A) (hg : gᵀ = g) (q : Block A) :
    TorsionFree (spatial (lift D g q)) :=
  leviCivita_torsion_free (spatial D) g q hg

/-- The variation of the reduced four-derivative action for a family
of metrics in either determinant sign. The flux is explicit. -/
theorem classification (hd : Commuting D) (hg : gᵀ = g) (hi : g*q = 1)
    (hu : IsUnit v) (hv : v^2 = g.det ∨ v^2 = -g.det) (c : Coeff)
    (P : FirstOrderAction.Conn 4 A) (J : Fin 4 → A) :
    let G := lift D g q
    D 0 (GravityBulk.correction D G q v c J -
      PalatiniVariation.first (spatial D) (spatial G) P g q v (shift D G q c) 0 1 0) =
      div D (surface c D G q v P J) :=
  four_derivative c (family hd hg hi hu hv) (torsion D hg q) P J

end
end FromAxioms.MetricDeterminant
