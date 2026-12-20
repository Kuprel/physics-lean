import math.CoupledReadout

/-!
# A full Jacobi transfer matrix from two sets of Gaussian probabilities

The original output momentum shifts recover the position blocks.
Negative position shifts at the output recover the velocity blocks.
In three dimensions there are six rows with seven comparisons each.
The construction uses the same initial preparation throughout.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Weyl Weyl.Model WithLp
open scoped Matrix.Norms.Operator InnerProductSpace Real

variable {m : ℕ}

def shift (i : Fin m) : Phase m := -(point (unitAxis i) 0)

def other (U : Packet m ≃ₗᵢ[ℂ] Packet m) (i : Fin m) (z : Phase m) :=
  let W := (system (Axis m)).W
  ‖⟪U (W z (packet m)), W (shift i) (U (packet m))⟫_ℂ‖ ^ 2

theorem normalized (U : Packet m ≃ₗᵢ[ℂ] Packet m) (i : Fin m) (z : Phase m) :
    ‖U ((system (Axis m)).W z (packet m))‖ = 1 ∧
    ‖(system (Axis m)).W (shift i) (U (packet m))‖ = 1 := by
  simp [packet_unit]

def lower (U : Packet m ≃ₗᵢ[ℂ] Packet m) : Report m where
  base i := other U i 0
  position i j := other U i (point (unitAxis j) 0)
  momentum i j := other U i (point 0 (unitAxis j))

abbrev Record (m : ℕ) := Report m × Report m

def read (U : Packet m ≃ₗᵢ[ℂ] Packet m) : Record m := (Coupled.read U,lower U)

variable [NeZero m] (F : Tidal m)

theorem backward (t : ℝ) (i : Fin m) :
    motion 1 F.cont t 0 (shift i) = pulled (C F t) (D F t) i := by
  have c : V F.K t (1,0) 0 = -(C F t)ᵀ := by
    have w := wronskian F.symm (deviation F.cont 0 (1,0)) (deviation F.cont t (1,0)) t 0
    simpa [C,JacobiEvolution.J,V,initial F.cont] using w
  have d : J F.K t (1,0) 0 = (D F t)ᵀ := by
    have w := wronskian F.symm (deviation F.cont 0 (0,1)) (deviation F.cont t (1,0)) t 0
    simpa [D,JacobiEvolution.J,V,initial F.cont] using w
  rw [shift,map_neg,parallel_motion F.cont one_ne_zero,one_smul,c,d,map_neg,
    LinearMap.neg_apply]
  change point _ (- -_) = _
  rw [neg_neg]
  rfl

theorem comparison {U : Operators (Packet m)}
    (h : Quantizes (system (Axis m)) (motion 1 F.cont) U)
    (t : ℝ) (i : Fin m) (z : Phase m) :
    other (U 0 t) i z = Real.exp (-π * ‖pulled (C F t) (D F t) i - z‖^2) := by
  let S := system (Axis m)
  let w := motion 1 F.cont t 0 (shift i)
  have e : motion 1 F.cont 0 t w = shift i := by
    unfold w
    rw [← (canonical_motion 1 F.cont F.symm).back,LinearEquiv.symm_apply_apply]
  have g := (h.implement 0 t).matrix_element w (S.W z (packet m)) (packet m)
  rw [e] at g
  change ‖⟪U 0 t (S.W z (packet m)), S.W (shift i) (U 0 t (packet m))⟫_ℂ‖ ^ 2 = _
  rw [g,S.move,S.mul,inner_smul_right,norm_mul,phase_norm,one_mul,packet_gaussian]
  rw [gaussian,Complex.norm_exp,sq,← Real.exp_add]
  simp only [w,backward,add_comm (-z),← sub_eq_add_neg,← Complex.ofReal_neg,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]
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

theorem lower_eq {U : Operators (Packet m)}
    (h : Quantizes (system (Axis m)) (motion 1 F.cont) U) (t : ℝ) :
    lower (U 0 t) = encode (C F t) (D F t) := by
  unfold lower encode
  congr 1
  · funext i
    rw [comparison F h,sub_zero]
  · funext i j
    rw [comparison F h,norm_sub_sq_real,prod_norm_sq_eq_of_L2 (point (unitAxis j) 0)]
    have e : ⟪pulled (C F t) (D F t) i, point (unitAxis j) 0⟫_ℝ = -D F t i j := by
      simp [prod_inner_apply,pulled,point,component]
    rw [e]
    simp only [point,toLp_fst,toLp_snd,unit_norm,norm_zero]
    congr 2
    ring
  · funext i j
    rw [comparison F h,norm_sub_sq_real,prod_norm_sq_eq_of_L2 (point 0 (unitAxis j))]
    have e : ⟪pulled (C F t) (D F t) i, point 0 (unitAxis j)⟫_ℝ = C F t i j := by
      simp [prod_inner_apply,pulled,point,component]
    rw [e]
    simp only [point,toLp_fst,toLp_snd,unit_norm,norm_zero]
    congr 2
    ring

def sample (t : ℝ) := read (F.propagator 0 t)

theorem sample_eq (t : ℝ) :
    sample F t = (encode (A F t) (B F t),encode (C F t) (D F t)) :=
  Prod.ext (Coupled.sample_eq F t) (lower_eq F F.implements t)

end
end Theory.JacobiEvolution.Coupled.Full
