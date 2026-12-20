import math.JacobiReadout

/-!
# Coupled Jacobi blocks from displaced Gaussian comparisons

In m dimensions take m output momentum shifts. For each, compare the
unshifted input and the 2m basis displacements. All inputs and both
quantum states in each comparison have unit norm. The two signed
position blocks can be read even when they are singular.
-/

namespace Theory.JacobiEvolution.Coupled
noncomputable section
open Matrix Weyl Weyl.Model WithLp
open scoped Matrix.Norms.Operator InnerProductSpace Real

variable {m : ℕ}

structure Report (m : ℕ) where
  base : Fin m → ℝ
  position : Fin m → Fin m → ℝ
  momentum : Fin m → Fin m → ℝ

def Report.A (p : Report m) : Screen m := Matrix.of fun i j =>
  (1 + Relational.cost (p.base i) - Relational.cost (p.momentum i j)) / 2

def Report.B (p : Report m) : Screen m := Matrix.of fun i j =>
  (Relational.cost (p.position i j) - Relational.cost (p.base i) - 1) / 2

def unitAxis (i : Fin m) : Axis m := toLp 2 (Pi.single i (1:ℝ))

def pulled (A B : Screen m) (i : Fin m) : Phase m :=
  point (-(Bᵀ).toEuclideanLin (unitAxis i)) ((Aᵀ).toEuclideanLin (unitAxis i))

def encode (A B : Screen m) : Report m where
  base i := Real.exp (-π * ‖pulled A B i‖^2)
  position i j := Real.exp (-π * (‖pulled A B i‖^2 + 1 + 2*B i j))
  momentum i j := Real.exp (-π * (‖pulled A B i‖^2 + 1 - 2*A i j))

private theorem cost_exp (x : ℝ) : Relational.cost (Real.exp (-π*x)) = x := by
  rw [Relational.cost,Real.log_exp]
  field_simp

@[simp] theorem A_encode (A B : Screen m) : (encode A B).A = A := by
  ext i j
  simp only [Report.A,Matrix.of_apply,encode,cost_exp]
  ring

@[simp] theorem B_encode (A B : Screen m) : (encode A B).B = B := by
  ext i j
  simp only [Report.B,Matrix.of_apply,encode,cost_exp]
  ring

def Report.Valid (p : Report m) := encode p.A p.B = p

def compare (U : Packet m ≃ₗᵢ[ℂ] Packet m) (i : Fin m) (z : Phase m) :=
  let W := (system (Axis m)).W
  ‖⟪U (W z (packet m)), W (point 0 (unitAxis i)) (U (packet m))⟫_ℂ‖ ^ 2

theorem normalized (U : Packet m ≃ₗᵢ[ℂ] Packet m) (i : Fin m) (z : Phase m) :
    ‖U ((system (Axis m)).W z (packet m))‖ = 1 ∧
    ‖(system (Axis m)).W (point 0 (unitAxis i)) (U (packet m))‖ = 1 := by
  simp [packet_unit]

def read (U : Packet m ≃ₗᵢ[ℂ] Packet m) : Report m where
  base i := compare U i 0
  position i j := compare U i (point (unitAxis j) 0)
  momentum i j := compare U i (point 0 (unitAxis j))

variable [NeZero m] (F : Tidal m)
def A := JacobiEvolution.J F.K 0 (1,0)
def B := JacobiEvolution.J F.K 0 (0,1)
def C := V F.K 0 (1,0)
def D := V F.K 0 (0,1)

theorem backward (t : ℝ) (i : Fin m) :
    motion 1 F.cont t 0 (point 0 (unitAxis i)) = pulled (A F t) (B F t) i := by
  have h := angular_motion F.cont (r := 1) one_ne_zero t 0 (unitAxis i)
  rw [one_smul,one_smul] at h
  have d : V F.K t (0,1) 0 = (A F t)ᵀ := by
    have w := wronskian F.symm (deviation F.cont 0 (1,0)) (deviation F.cont t (0,1)) t 0
    simpa [A,JacobiEvolution.J,V,initial F.cont] using w
  have b := reciprocal F.cont F.symm 0 t
  rw [h,d,← neg_eq_iff_eq_neg.mpr b,map_neg,LinearMap.neg_apply]
  rfl

theorem comparison {U : Operators (Packet m)}
    (h : Quantizes (system (Axis m)) (motion 1 F.cont) U)
    (t : ℝ) (i : Fin m) (z : Phase m) :
    compare (U 0 t) i z = Real.exp (-π * ‖pulled (A F t) (B F t) i - z‖^2) := by
  let S := system (Axis m)
  let w := motion 1 F.cont t 0 (point 0 (unitAxis i))
  have e : motion 1 F.cont 0 t w = point 0 (unitAxis i) := by
    unfold w
    rw [← (canonical_motion 1 F.cont F.symm).back,LinearEquiv.symm_apply_apply]
  have g := (h.implement 0 t).matrix_element w (S.W z (packet m)) (packet m)
  rw [e] at g
  change ‖⟪U 0 t (S.W z (packet m)), S.W (point 0 (unitAxis i)) (U 0 t (packet m))⟫_ℂ‖ ^ 2 = _
  rw [g,S.move,S.mul,inner_smul_right,norm_mul,phase_norm,one_mul,packet_gaussian]
  rw [gaussian,Complex.norm_exp,sq,← Real.exp_add]
  simp only [w,backward,add_comm (-z),← sub_eq_add_neg,← Complex.ofReal_neg,← Complex.ofReal_ofNat,
    ← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]
  congr 1
  ring

omit [NeZero m] in
private theorem component (M : Screen m) (i j : Fin m) :
    ⟪(Mᵀ).toEuclideanLin (unitAxis i),unitAxis j⟫_ℝ = M i j := by
  simp [unitAxis,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,Matrix.toLpLin_apply]

omit [NeZero m] in
private theorem unit_norm (j : Fin m) : ‖unitAxis j‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [unitAxis]

theorem readout {U : Operators (Packet m)}
    (h : Quantizes (system (Axis m)) (motion 1 F.cont) U) (t : ℝ) :
    read (U 0 t) = encode (A F t) (B F t) := by
  unfold read encode
  congr 1
  · funext i
    rw [comparison F h,sub_zero]
  · funext i j
    rw [comparison F h,norm_sub_sq_real,prod_norm_sq_eq_of_L2 (point (unitAxis j) 0)]
    have e : ⟪pulled (A F t) (B F t) i, point (unitAxis j) 0⟫_ℝ = -B F t i j := by
      simp [prod_inner_apply,pulled,point,component]
    rw [e]
    simp only [point,toLp_fst,toLp_snd,unit_norm,norm_zero]
    congr 2
    ring
  · funext i j
    rw [comparison F h,norm_sub_sq_real,prod_norm_sq_eq_of_L2 (point 0 (unitAxis j))]
    have e : ⟪pulled (A F t) (B F t) i, point 0 (unitAxis j)⟫_ℝ = A F t i j := by
      simp [prod_inner_apply,pulled,point,component]
    rw [e]
    simp only [point,toLp_fst,toLp_snd,unit_norm,norm_zero]
    congr 2
    ring

def sample (t : ℝ) := read (F.propagator 0 t)

theorem sample_eq (t : ℝ) : sample F t = encode (A F t) (B F t) :=
  readout F F.implements t

@[simp] theorem read_A (t : ℝ) : (sample F t).A = A F t := by rw [sample_eq,A_encode]
@[simp] theorem read_B (t : ℝ) : (sample F t).B = B F t := by rw [sample_eq,B_encode]

end
end Theory.JacobiEvolution.Coupled
