import FromAxioms.GravityDensity

/-!
# Boundary terms in the leading derivative sector

The derivatives on a multiplet and on its dual have opposite
connection terms. Include the volume factor in the flux. This keeps
the surface term even for a nonconstant metric. The equalities are
local and require no boundary condition.
-/
namespace FromAxioms.ActionBoundary
open Matrix FirstOrderAction Curvature
noncomputable section
variable {A : Type*} [CommRing A] [Algebra ℝ A] {n m : ℕ}

def D (δ : Derivation ℝ A A) (W : Mat m A) (v : Fin m → A) :=
  (fun i => δ (v i)) + W *ᵥ v

def dual (δ : Derivation ℝ A A) (W : Mat m A) (u : Fin m → A) :=
  (fun i => δ (u i)) - u ᵥ* W

theorem product (δ : Derivation ℝ A A) (W : Mat m A) (u v : Fin m → A) :
    δ (u ⬝ᵥ v) = dual δ W u ⬝ᵥ v + u ⬝ᵥ D δ W v := by
  rw [dual,D,sub_dotProduct,dotProduct_add,dotProduct_mulVec,sub_add_add_cancel]
  simp only [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (δ : Fin n → Derivation ℝ A A) (W : Fin n → Mat m A) (u v : Fin m → A)

/-- Move a derivative off the barred field. J includes the vierbein
and spin matrices as well as the unbarred field. -/
theorem first (J : Fin n → Fin m → A) :
    (∑ i, dual (δ i) (W i) u ⬝ᵥ J i) =
      (∑ i, δ i (u ⬝ᵥ J i)) - u ⬝ᵥ (∑ i, D (δ i) (W i) (J i)) := by
  rw [eq_sub_iff_add_eq,dotProduct_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (product (δ i) (W i) u (J i)).symm

variable (H : Mat n A)

def flux (i : Fin n) := ∑ j, H i j • D (δ j) (W j) v
def second := ∑ i, D (δ i) (W i) (flux δ W v H i)
def kinetic := ∑ i, ∑ j, H i j * (dual (δ i) (W i) u ⬝ᵥ D (δ j) (W j) v)

/-- With H = √(-g) g⁻¹ the covariant Laplacian introduces no new
bulk coefficient. This also applies to arbitrary spectator flavours. -/
theorem second_order :
    u ⬝ᵥ second δ W v H =
      (∑ i, δ i (u ⬝ᵥ flux δ W v H i)) - kinetic δ W u v H := by
  have h := first δ W u (flux δ W v H)
  rw [eq_sub_iff_add_eq,add_comm]
  rw [eq_sub_iff_add_eq] at h
  simpa only [second,flux,kinetic,dotProduct_sum,dotProduct_smul,smul_eq_mul] using h

/-- The contraction of curvature against a volume tensor vanishes for a
torsion-free connection, even before antisymmetrizing the first slot. -/
theorem cyclic_curvature (Γ : Conn n A) (free : TorsionFree Γ) (g : Mat n A)
    (a b c d : Fin n) :
    (g * curvature δ Γ c d) a b + (g * curvature δ Γ d b) a c +
      (g * curvature δ Γ b c) a d = 0 := by
  simp only [Matrix.mul_apply,← Finset.sum_add_distrib,← mul_add,
    first_bianchi δ Γ free, mul_zero, Finset.sum_const_zero]

section Orientation

def P (X Y : Mat m A) := (X * Y).trace
def bracket (X Y : Mat m A) := X * Y - Y * X

section
omit [Algebra ℝ A]

private theorem sym (X Y : Mat m A) : P X Y = P Y X := trace_mul_comm X Y

private theorem invariant (X Y Z : Mat m A) :
    P (bracket X Y) Z = P X (bracket Y Z) := by
  simp only [P,bracket,sub_mul,mul_sub,trace_sub]
  rw [trace_mul_cycle Y X Z,trace_mul_cycle Z Y X,mul_assoc,mul_assoc]

private theorem cycle (X Y Z : Mat m A) :
    P X (bracket Y Z) = P Y (bracket Z X) := by rw [sym,invariant]

private theorem quartic (X Y Z T : Mat m A) :
    P (bracket X Y) (bracket Z T) - P (bracket X Z) (bracket Y T) +
      P (bracket X T) (bracket Y Z) = 0 := by
  have h : bracket Y (bracket Z T) - bracket Z (bracket Y T) +
      bracket T (bracket Y Z) = 0 := by unfold bracket; noncomm_ring
  rw [invariant,invariant,invariant]
  simp only [P,← trace_sub,← trace_add,← mul_sub,← mul_add,h,mul_zero,trace_zero]

end

private theorem derivative (d : Derivation ℝ A A) (X Y : Mat m A) :
    d (P X Y) = P (dMat d X) Y + P X (dMat d Y) := by
  rw [P,map_trace,dMat_mul,trace_add]
  rfl

private theorem cubic (d : Derivation ℝ A A) (X Y Z : Mat m A) :
    d (P X (bracket Y Z)) =
      P (dMat d X) (bracket Y Z) + P (dMat d Y) (bracket Z X) +
      P (dMat d Z) (bracket X Y) := by
  rw [derivative,← cycle X (dMat d Y) Z,cycle (dMat d Z) X Y]
  simp only [P,bracket,dMat_sub,dMat_mul,mul_sub,mul_add,trace_add,trace_sub]
  abel

variable (A₁ : Fin n → Mat m A)

def curl (i j : Fin n) := dMat (δ i) (A₁ j) - dMat (δ j) (A₁ i)
def F (i j : Fin n) := curl δ A₁ i j + bracket (A₁ i) (A₁ j)

def quadratic (i j k : Fin n) :=
  P (A₁ i) (curl δ A₁ j k) + P (A₁ j) (curl δ A₁ k i) + P (A₁ k) (curl δ A₁ i j)

def cs (i j k : Fin n) :=
  quadratic δ A₁ i j k + 2 * P (A₁ i) (bracket (A₁ j) (A₁ k))

section
omit [Algebra ℝ A]

private theorem add_left (X Y Z : Mat m A) : P (X+Y) Z = P X Z + P Y Z := by
  simp [P,add_mul]

private theorem add_right (X Y Z : Mat m A) : P X (Y+Z) = P X Y + P X Z := by
  simp [P,mul_add]

private theorem sub_left (X Y Z : Mat m A) : P (X-Y) Z = P X Z - P Y Z := by
  simp [P,sub_mul]

private theorem sub_right (X Y Z : Mat m A) : P X (Y-Z) = P X Y - P X Z := by
  simp [P,mul_sub]

private theorem swap (X Y Z : Mat m A) : P X (bracket Z Y) = -P X (bracket Y Z) := by
  simp [bracket,sub_right]

end

private theorem abelian (hδ : Commuting δ) (i j k l : Fin n) :
    δ i (quadratic δ A₁ j k l) - δ j (quadratic δ A₁ i k l) +
    δ k (quadratic δ A₁ i j l) - δ l (quadratic δ A₁ i j k) =
      2 * (P (curl δ A₁ i j) (curl δ A₁ k l) - P (curl δ A₁ i k) (curl δ A₁ j l) +
        P (curl δ A₁ i l) (curl δ A₁ j k)) := by
  simp only [quadratic,map_add,derivative]
  have mixed (a b : Fin n) (M : Mat m A) :
      dMat (δ a) (dMat (δ b) M) = dMat (δ b) (dMat (δ a) M) := by
    ext x y
    exact hδ a b _
  simp only [curl,dMat_sub,mixed,sub_left,sub_right,sym]
  ring

set_option maxHeartbeats 800000 in
/-- Local Chern–Simons identity for an arbitrary matrix-valued
connection. No global trivialization or vanishing flux is inferred. -/
theorem pontryagin (hδ : Commuting δ) (i j k l : Fin n) :
    δ i (cs δ A₁ j k l) - δ j (cs δ A₁ i k l) +
    δ k (cs δ A₁ i j l) - δ l (cs δ A₁ i j k) =
      2 * (P (F δ A₁ i j) (F δ A₁ k l) - P (F δ A₁ i k) (F δ A₁ j l) +
        P (F δ A₁ i l) (F δ A₁ j k)) := by
  have h := abelian δ A₁ hδ i j k l
  have q := quartic (A₁ i) (A₁ j) (A₁ k) (A₁ l)
  simp only [cs,F,two_mul,map_add,cubic,add_left,add_right] at *
  simp only [sym (bracket _ _) (dMat _ _),curl,sub_left,sub_right,
    swap _ (A₁ i) (A₁ l),swap _ (A₁ i) (A₁ k),swap _ (A₁ j) (A₁ l)] at *
  linear_combination h - 2*q

end Orientation
end
end FromAxioms.ActionBoundary
