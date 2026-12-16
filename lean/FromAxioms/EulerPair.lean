import FromAxioms.CharacteristicForm

/-!
# The polarized Pfaffian in four dimensions

The six terms pair complementary antisymmetric slots. Acting on both
slots of each bivector contributes the trace of the generator. This
is exactly the term from differentiating the oriented volume density.
-/
namespace FromAxioms.EulerPair
noncomputable section
open Matrix Curvature CharacteristicForm
variable {A : Type*} [CommRing A]

def pf (X Y : Block A) :=
  X 0 1*Y 2 3 + X 2 3*Y 0 1 - X 0 2*Y 1 3 - X 1 3*Y 0 2 +
    X 0 3*Y 1 2 + X 1 2*Y 0 3

theorem symmetric (X Y : Block A) : pf X Y = pf Y X := by unfold pf; ring

theorem add (X Y Z : Block A) : pf (X+Y) Z = pf X Z + pf Y Z := by
  simp only [pf,Matrix.add_apply]
  ring

variable [Algebra ℝ A]

theorem leibniz (D : Derivation ℝ A A) (X Y : Block A) :
    D (pf X Y) = pf (dMat D X) Y + pf (dMat D Y) X := by
  simp only [pf,map_add,map_sub,Derivation.leibniz,smul_eq_mul,dMat_apply]
  ring

def action (M X : Block A) := M * X + X * Mᵀ

def slots (X : Block A) : Block A :=
  !![0, X 0 1, X 0 2, X 0 3;
    -X 0 1,0,X 1 2,X 1 3;
    -X 0 2,-X 1 2,0,X 2 3;
    -X 0 3,-X 1 3,-X 2 3,0]

theorem skew {X : Block A} (h : Xᵀ = -X) : X = slots X := by
  have ha (i j : Fin 4) : X i j = -X j i := congrFun (congrFun h j) i
  have hd (i : Fin 4) : X i i = 0 := eq_zero_of_eq_neg (ha i i)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slots,hd] <;> apply ha

set_option maxHeartbeats 800000 in
theorem weight (M : Block A) {X Y : Block A} (hx : Xᵀ = -X) (hy : Yᵀ = -Y) :
    pf (action M X) Y + pf (action M Y) X = M.trace * pf X Y := by
  rw [skew hx,skew hy]
  simp only [pf,action,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_four,
    Matrix.trace,diag_apply,transpose_apply]
  simp [slots]
  ring

def pairing (v : A) (q X Y : Block A) := v * pf (X*q) (Y*q)

omit [Algebra ℝ A] in
theorem additive (v : A) (q X Y Z : Block A) :
    pairing v q (X+Y) Z = pairing v q X Z + pairing v q Y Z := by
  rw [pairing,add_mul,add,mul_add]
  rfl

variable (D : I → Derivation ℝ A A) (G : I → Block A) (q : Block A)

theorem transport (i : I) (hq : dMat (D i) q = -(G i * q) - q * (G i)ᵀ) (X : Block A) :
    cov D G i X * q = dMat (D i) (X*q) + action (G i) (X*q) := by
  rw [cov,dMat_mul,hq,action]
  noncomm_ring

theorem product (i : I) (hq : dMat (D i) q = -(G i * q) - q * (G i)ᵀ) {v : A}
    (hv : D i v = (G i).trace * v) {X Y : Block A}
    (hx : (X*q)ᵀ = -(X*q)) (hy : (Y*q)ᵀ = -(Y*q)) :
    D i (pairing v q X Y) =
      pairing v q (cov D G i X) Y + pairing v q (cov D G i Y) X := by
  simp only [pairing,Derivation.leibniz,smul_eq_mul,hv,leibniz,transport D G q i hq,add]
  linear_combination -v * weight (G i) hx hy

variable (g : Block A) (v : A)

structure MetricFamily : Prop where
  commute : Commuting D
  symm : gᵀ = g
  inverse : g*q = 1
  parallel : ∀ i, dMat (D i) g = (G i)ᵀ * g + g * G i
  volume : ∀ i, D i v = (G i).trace * v

variable {D G q g v}

theorem MetricFamily.skew_field (h : MetricFamily D G q g v) (i j : I) :
    (field D G i j * q)ᵀ = -(field D G i j * q) := by
  let f : Fin 4 → I := ![i,j,i,j]
  exact Maxwell.raised_curvature_antisymm (D ∘ f) (G ∘ f) g q
    (fun a b => h.commute (f a) (f b)) h.symm h.inverse
    (fun a => h.parallel (f a)) 0 1

theorem MetricFamily.inverse_derivative (h : MetricFamily D G q g v) (i : I) :
    dMat (D i) q = -(G i * q) - q * (G i)ᵀ :=
  dMat_inverse (fun _ => D i) (fun _ => G i) g q h.inverse (fun _ => h.parallel i) 0

theorem variation (h : MetricFamily D G q g v) :
    D 0 (fourForm (paired D G (pairing v q)) 1 2 3 4) =
      div D (flux (paired D G (pairing v q))) :=
  transgression D G (pairing v q) h.commute (additive v q)
    (fun i _ _ _ _ => product D G q i (h.inverse_derivative i) (h.volume i)
      (h.skew_field _ _) (h.skew_field _ _))

end
end FromAxioms.EulerPair
