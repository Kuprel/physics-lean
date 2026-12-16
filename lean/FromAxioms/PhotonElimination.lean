import FromAxioms.PhotonAction

/-!
# Vary the two fields and solve for the massive vector

Couple the current J to the photon A. Only the neutral field B carries a
Proca mass. Stationarity is tested against all variations of both fields,
including longitudinal variations. The denominator is nonzero throughout
the low-energy band used below.
-/
namespace FromAxioms.PhotonElimination
noncomputable section
open Forces MassiveResponse PhotonAction

def stationary (M g : ℝ) (k J A B : Vec) : Prop :=
  ∀ X Y : Vec, HasDerivAt (fun t : ℝ =>
    action M g (-1) (-g) 0 k (A + t • X) (B + t • Y) - kdot J (A + t • X)) 0 0

def light (g : ℝ) (k A B : Vec) := leading k A + g • leading k B

def heavy (M g : ℝ) (k A B : Vec) := leading k B + M^2 • B + g • leading k A

private theorem kinetic_path (k A B X Y : Vec) (t : ℝ) :
    kinetic k (A + t • X) (B + t • Y) =
      kinetic k A B + t * kinetic k X B + t * (kinetic k Y A + t * kinetic k Y X) := by
  rw [kinetic_linear, kinetic_symm _ _ B, kinetic_linear, kinetic_symm k B A,
    kinetic_symm k B X, kinetic_symm k _ Y, kinetic_linear]

private theorem norm_path (B Y : Vec) (t : ℝ) :
    kdot (B + t • Y) (B + t • Y) =
      kdot B B + t * kdot Y B + t * (kdot Y B + t * kdot Y Y) := by
  rw [add_right, scale_right, symmetric _ B, add_right, scale_right, symmetric B Y,
    symmetric (B + t • Y) Y, add_right, scale_right]

theorem variation (M g : ℝ) (k J A B X Y : Vec) :
    HasDerivAt (fun t : ℝ =>
      action M g (-1) (-g) 0 k (A + t • X) (B + t • Y) - kdot J (A + t • X))
      (kdot X (light g k A B - J) + kdot Y (heavy M g k A B)) 0 := by
  let L := kdot X (light g k A B - J) + kdot Y (heavy M g k A B)
  let Q := action M g (-1) (-g) 0 k X Y
  let C := action M g (-1) (-g) 0 k A B - kdot J A
  have hp : (fun t : ℝ =>
      action M g (-1) (-g) 0 k (A + t • X) (B + t • Y) - kdot J (A + t • X)) =
      fun t => C + t * (L + t * Q) := by
    funext t
    unfold C L Q light heavy
    rw [sub_eq_add_neg (leading k A + _), ← neg_one_smul ℝ J]
    simp only [density, kinetic_path, norm_path, kinetic_symm k Y X]
    simp only [add_right, scale_right]
    rw [symmetric J X]
    unfold kinetic
    ring
  rw [hp]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using (ht.mul ((ht.mul_const Q).const_add L)).const_add C

theorem field_equations (M g : ℝ) (k J A B : Vec) :
    stationary M g k J A B ↔ light g k A B = J ∧ heavy M g k A B = 0 := by
  constructor
  · intro h
    have hv (X Y : Vec) := (variation M g k J A B X Y).unique (h X Y)
    constructor
    · apply sub_eq_zero.mp
      apply nondegenerate
      intro X
      simpa only [symmetric X (light g k A B - J), symmetric 0 (heavy M g k A B),
        zero_right, add_zero] using hv X 0
    · apply nondegenerate
      intro Y
      simpa only [symmetric Y (heavy M g k A B), symmetric 0 (light g k A B - J),
        zero_right, zero_add] using hv 0 Y
  · rintro ⟨ha, hb⟩ X Y
    simpa only [ha, hb, sub_self, zero_right, add_zero] using variation M g k J A B X Y

variable {M g : ℝ} {k A B : Vec}

/-- The longitudinal constraint follows from the massive equation itself. -/
theorem constraint (hm : 0 < M) (h : heavy M g k A B = 0) : kdot k B = 0 := by
  have ht := congrArg (kdot k) h
  simp only [heavy, add_right, scale_right, transverse, zero_right, zero_add, mul_zero,
    add_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hm.ne')

def response (M g : ℝ) (k A : Vec) := (-(g / (M^2 + ksq k))) • leading k A

theorem denominator (hk : |ksq k| < M^2) : 0 < M^2 + ksq k := by
  linarith [(abs_lt.mp hk).1]

theorem eliminate (hm : 0 < M) (hk : |ksq k| < M^2) :
    heavy M g k A B = 0 ↔ B = response M g k A := by
  have hd := (denominator hk).ne'
  have aux (V : Vec) (ht : kdot k V = 0) :
      heavy M g k A V = (M^2 + ksq k) • (V - response M g k A) := by
    rw [heavy, form k V, ht, neg_zero, zero_smul, add_zero, smul_sub, response, smul_smul,
      mul_neg, mul_div_cancel₀ _ hd, neg_smul, sub_neg_eq_add, add_smul, add_comm (M^2 • V)]
  constructor
  · intro h
    rw [aux B (constraint hm h)] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hd)
  · rintro rfl
    have ht : kdot k (response M g k A) = 0 := by
      rw [response, scale_right, transverse, mul_zero]
    rw [aux _ ht, sub_self, smul_zero]

/-- Exact photon operator, before truncating in momentum. -/
def effective (M g : ℝ) (k A : Vec) :=
  (1 - g^2 * ksq k / (M^2 + ksq k)) • leading k A

theorem substitute (M g : ℝ) (k A : Vec) :
    light g k A (response M g k A) = effective M g k A := by
  have hl : leading k (response M g k A) =
      (-(g / (M^2 + ksq k))) • ksq k • leading k A :=
    (map_smul (maxwell k) _ _).trans (by rw [← show leading k (leading k A) =
      maxwell k (leading k A) from rfl, square])
  rw [light, hl, smul_smul, smul_smul, effective]
  nth_rw 1 [← one_smul ℝ (leading k A)]
  rw [← add_smul]
  congr 1
  ring

theorem full_solution (hm : 0 < M) (hk : |ksq k| < M^2) (g : ℝ) (J A : Vec) :
    (∃ B, stationary M g k J A B) ↔ effective M g k A = J := by
  simp_rw [field_equations, eliminate hm hk]
  simp [substitute]

theorem conserved (M g : ℝ) (k A : Vec) : kdot k (effective M g k A) = 0 := by
  rw [effective, scale_right, transverse, mul_zero]

theorem gauge_invariant (M g : ℝ) (k A : Vec) (s : ℝ) :
    effective M g k (A + s • k) = effective M g k A := by
  have h : leading k (A + s • k) = leading k A + leading k (s • k) :=
    map_add (maxwell k) _ _
  rw [effective, h, pure_gauge, add_zero, effective]

end
end FromAxioms.PhotonElimination
