import FromAxioms.SpinTwoConnection

/-!
# Stationarity in the auxiliary connection

The first-order action is linear in the density and quadratic in the
connection. Move the connection variation into the density equation,
using the covariant divergence identity from PalatiniVariation. The
result determines the metric response even if one only knows that the
connection is stationary.
-/
namespace FromAxioms.SpinTwoMode
noncomputable section
open Matrix Forces Curvature FirstOrderAction VariationalResponse

def bilinear (C P : Connection) := pair flat (product C P)

def cross (C P : Connection) := bilinear C P + bilinear P C

def action (k : Vec) (h : Field) (C : Connection) := mixed k h C + bilinear C C

theorem compat_density (k : Vec) {h : Field} (hh : Sym h) (d i j : Fin 4) :
    sgn j * connection k h d i j + sgn i * connection k h d j i =
      -(k d * (sgn i * sgn j * h i j)) := by
  simp only [connection, of_apply, hh j i, hh d i, hh d j]
  ring

theorem adjoint (k : Vec) {h : Field} (hh : Sym h) (P : Connection) (d : Fin 4) :
    pair flat (PalatiniVariation.correction (connection k h) (current P) d) =
      -(k d) * pair (density h) (current P d) := by
  let C := connection k h d
  let X := current P d
  have diag (Y : Tensor) : pair flat Y = ∑ i, sgn i * Y i i := by
    simp [pair, flat, diagonal_apply]
  have move :
      pair flat (Cᵀ * X) + pair flat (X * C) =
        ∑ i, ∑ j, -(k d * (sgn i * sgn j * h i j)) * X i j := by
    rw [diag, diag]
    simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => sgn i * (C j i * X j i))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← compat_density k hh]
    unfold C
    ring
  change pair flat (C.trace • X - Cᵀ * X - X * C) = -(k d) * pair (density h) X
  rw [PalatiniVariation.pair_sub, PalatiniVariation.pair_sub, sub_sub, move,
    pair_comm flat (_ • _), pair_smul, pair_comm X flat]
  have ct : C.trace = -(k d * tr h) / 2 := trace_connection k hh d
  rw [ct]
  simp only [pair, flat_entry, density_entry, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Stationarity holds against arbitrary connection increments. -/
theorem cancellation (k : Vec) {h : Field} (hh : Sym h) (P : Connection) :
    cross (connection k h) P = -mixed k h P := by
  have he : product (connection k h) P + product P (connection k h) =
      ∑ d, PalatiniVariation.correction (connection k h) (current P) d := by
    have hv := PalatiniVariation.variation (fun _ => 0) (connection k h) P (torsion k hh)
    rw [linear_current, Finset.sum_add_distrib, add_assoc] at hv
    exact add_left_cancel hv
  rw [cross, bilinear, bilinear, ← pair_add, he, mixed, linearRicci, pair_sum, pair_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [adjoint k hh, pair_comm (density h) (_ • _), pair_smul,
    pair_comm (current P d), neg_mul]

theorem reciprocal : Reciprocity.Reciprocal 1 (-1) 1 (-1) 1 := by
  intro k h u hh hu
  have he : cross (connection k h) (connection k u) =
      cross (connection k u) (connection k h) := add_comm _ _
  rw [cancellation k hh, cancellation k hu, response k hu, response k hh] at he
  linarith

theorem mixed_line (k : Vec) (h : Field) (C P : Connection) (t : ℝ) :
    mixed k h (C + t • P) = mixed k h C + t * mixed k h P := by
  have he : linearRicci k (C + t • P) = linearRicci k C + t • linearRicci k P := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, entry, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_sub, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [mixed, he, pair_add, pair_comm _ (_ • _), pair_smul, pair_comm (linearRicci k P)]
  rfl

theorem left (C P Z : Connection) (t : ℝ) :
    bilinear (C + t • P) Z = bilinear C Z + t * bilinear P Z := by
  have he : product (C + t • P) Z = product C Z + t • product P Z := by
    ext i j
    simp only [product, of_apply, Pi.add_apply, Pi.smul_apply, add_mul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [bilinear, he, pair_add, pair_comm flat (_ • _), pair_smul, pair_comm (product P Z)]
  rfl

theorem right (Z C P : Connection) (t : ℝ) :
    bilinear Z (C + t • P) = bilinear Z C + t * bilinear Z P := by
  have he : product Z (C + t • P) = product Z C + t • product Z P := by
    ext i j
    simp only [product, of_apply, Pi.add_apply, Pi.smul_apply, mul_add, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [bilinear, he, pair_add, pair_comm flat (_ • _), pair_smul, pair_comm (product Z P)]
  rfl

theorem derivative (k : Vec) (h : Field) (C P : Connection) :
    HasDerivAt (fun t : ℝ => action k h (C + t • P)) (mixed k h P + cross C P) 0 := by
  have he (t : ℝ) : action k h (C + t • P) =
      action k h C + t * (mixed k h P + cross C P) + t^2 * bilinear P P := by
    rw [action, action, mixed_line, left, right, right, cross]
    ring
  rw [funext he]
  simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const
    (mixed k h P + cross C P)).const_add (action k h C)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (bilinear P P)))

def Stationary (k : Vec) (h : Field) (C : Connection) : Prop :=
  TorsionFree C ∧ ∀ P : Connection, TorsionFree P →
    HasDerivAt (fun t : ℝ => action k h (C + t • P)) 0 0

variable {k : Vec} {h : Field} {C : Connection}

theorem stationary (k : Vec) (hh : Sym h) : Stationary k h (connection k h) := by
  refine ⟨torsion k hh, fun P _ => ?_⟩
  simpa only [cancellation k hh, add_neg_cancel] using derivative k h (connection k h) P

theorem Stationary.test (hc : Stationary k h C) (P : Connection) (hp : TorsionFree P) :
    mixed k h P + cross C P = 0 :=
  (derivative k h C P).unique (hc.2 P hp)

/-- The response obtained after eliminating the auxiliary field is
independent of which stationary connection is used. -/
theorem Stationary.response_eq (hc : Stationary k h C) (hh : Sym h)
    {u : Field} (hu : Sym u) :
    mixed k u C = -(1/2 : ℝ) * Reciprocity.pair u (candidate 1 (-1) 1 (-1) 1 k h) := by
  have he := hc.test _ (torsion k hu)
  rw [show cross C (connection k u) = cross (connection k u) C from add_comm _ _,
    cancellation k hu, response k hu, ← reciprocal k h u hh hu] at he
  linarith

theorem Stationary.reduced (hc : Stationary k h C) (hh : Sym h) :
    action k h C = -(1/2 : ℝ) * FierzPauli.free k h := by
  have ht := hc.test C hc.1
  rw [cross] at ht
  rw [action, FierzPauli.free, FierzPauli.kernel k hh]
  linarith [hc.response_eq hh hh]

end
end FromAxioms.SpinTwoMode
