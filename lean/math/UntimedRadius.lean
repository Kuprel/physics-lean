import math.JacobiOscillator

/-!
# Reading both time and radius from untimed records

The event type carries no order, topology or time coordinate. On the open
branch about the preparation, one nondegenerate record fixes the common
radius and all elapsed times are computed from the probability triples.
The radius formula is independent of the branch.
-/

namespace Theory.EinsteinGeometry.NullPacket.Radius
noncomputable section
open JacobiEvolution.Relational Set
open scoped Real

def branch (L t : ℝ) := t/L ∈ Ioo (-(π/2)) (π/2)

/-- Inferred normal curvature, also meaningful before choosing a branch. -/
def frequencySq (p : Record) := (1 - p.A^2) / p.B^2

def radius (p : Record) := Real.sqrt (1 / frequencySq p)

def elapsed (L : ℝ) (p : Record) := L * Real.arctan (p.B / (L*p.A))

/-- A condition entirely on a record and a number. -/
def ellipse (L : ℝ) (p : Record) :=
  p.Valid ∧ 0 < p.A ∧ p.A^2 + (p.B/L)^2 = 1

variable {L M t u : ℝ} {p : Record}

theorem phase_curve (l : L ≠ 0) (t : ℝ) :
    (snapshot L t).A^2 + ((snapshot L t).B/L)^2 = 1 := by
  rw [snapshot_eq l,A_encode,B_encode,mul_div_cancel_left₀ _ l]
  exact Real.cos_sq_add_sin_sq _

theorem frequency_of (l : L ≠ 0) (b : p.B ≠ 0)
    (eq : p.A^2 + (p.B/L)^2 = 1) : frequencySq p = 1/L^2 := by
  have h : 1 - p.A^2 = (p.B/L)^2 := by linarith
  rw [frequencySq,h]
  field_simp

theorem radius_of (l : 0 < L) (b : p.B ≠ 0)
    (eq : p.A^2 + (p.B/L)^2 = 1) : radius p = L := by
  rw [radius,frequency_of l.ne' b eq,one_div,one_div,inv_inv,Real.sqrt_sq l.le]

theorem read_radius (l : 0 < L) (b : (snapshot L t).B ≠ 0) :
    radius (snapshot L t) = L := radius_of l b (phase_curve l.ne' t)

open RayTransport AntiDeSitter Curvature in
theorem scalar_from_record {L t : ℝ} (l : 0 < L) (b : (snapshot L t).B ≠ 0) (x : Pt) :
    -12 * frequencySq (snapshot L t) =
      ev x (Curvature.scalar (smoothD 4) (Rays.LC (ads 3 L) (adsInv 3 L)) (adsInv 3 L)) := by
  rw [scalar_value l.ne', frequency_of l.ne' b (phase_curve l.ne' t),mul_one_div]

theorem read_time (l : L ≠ 0) (w : branch L t) :
    elapsed L (snapshot L t) = t := by
  rw [elapsed,snapshot_eq l,A_encode,B_encode,mul_div_mul_left _ _ l,
    ← Real.tan_eq_sin_div_cos, Real.arctan_tan w.1 w.2,mul_div_cancel₀ _ l]

theorem time_in_branch (l : L ≠ 0) (p : Record) : branch L (elapsed L p) := by
  rw [branch,elapsed,mul_div_cancel_left₀ _ l]
  exact Real.arctan_mem_Ioo _

private theorem recover_angle {a b : ℝ} (h : 0 < a) (c : a^2 + b^2 = 1) :
    Real.cos (Real.arctan (b/a)) = a ∧ Real.sin (Real.arctan (b/a)) = b := by
  have e : 1 + (b/a)^2 = (1/a)^2 := by field_simp; linarith
  rw [Real.cos_arctan,Real.sin_arctan,e,Real.sqrt_sq (by positivity)]
  constructor <;> field_simp

theorem reproduce (l : L ≠ 0) (h : ellipse L p) :
    snapshot L (elapsed L p) = p := by
  obtain ⟨v,a,c⟩ := h
  have r := recover_angle a c
  rw [snapshot_eq l,elapsed,mul_div_cancel_left₀ _ l,show p.B / (L*p.A) = (p.B/L)/p.A by ring,
    r.1,r.2,mul_div_cancel₀ _ l]
  exact p.valid_iff.mp v

theorem check_ellipse (l : L ≠ 0) (w : branch L t) :
    ellipse L (snapshot L t) := by
  refine ⟨?_,?_,phase_curve l t⟩
  · rw [Record.valid_iff,snapshot_eq l,A_encode,B_encode]
  · rw [snapshot_eq l,A_encode]
    exact Real.cos_pos_of_mem_Ioo w

variable {E : Type*}

/-- The witness j can be any event with B nonzero. -/
def Consistent (P : E → Record) (j : E) :=
  (P j).B ≠ 0 ∧ 0 < radius (P j) ∧ ∀ e, ellipse (radius (P j)) (P e)

def Fits (P : E → Record) (L : ℝ) (τ : E → ℝ) :=
  0 < L ∧ ∀ e, branch L (τ e) ∧ snapshot L (τ e) = P e

def decode (P : E → Record) (j : E) : ℝ × (E → ℝ) :=
  (radius (P j),fun e => elapsed (radius (P j)) (P e))

variable {P : E → Record} {j : E} {τ : E → ℝ}

theorem Fits.decode_eq (h : Fits P L τ) (b : (P j).B ≠ 0) :
    decode P j = (L,τ) := by
  have r : radius (P j) = L := by
    rw [← (h.2 j).2] at b ⊢
    exact read_radius h.1 b
  rw [decode,r]
  congr 1
  funext e
  rw [← (h.2 e).2,read_time h.1.ne' (h.2 e).1]

theorem Consistent.realized (h : Consistent P j) :
    Fits P (decode P j).1 (decode P j).2 :=
  ⟨h.2.1,fun e => ⟨time_in_branch h.2.1.ne' _,reproduce h.2.1.ne' (h.2.2 e)⟩⟩

/-- Exact test on any collection, including one record. -/
theorem untimed_iff (b : (P j).B ≠ 0) :
    Consistent P j ↔ ∃! z : ℝ × (E → ℝ), Fits P z.1 z.2 := by
  constructor
  · intro h
    exact ⟨decode P j,h.realized,fun z hz => (hz.decode_eq b).symm⟩
  · rintro ⟨⟨L,τ⟩,h,_⟩
    change Fits P L τ at h
    have r : radius (P j) = L := congrArg Prod.fst (h.decode_eq b)
    refine ⟨b,by rw [r]; exact h.1, fun e => ?_⟩
    rw [r,← (h.2 e).2]
    exact check_ellipse h.1.ne' (h.2 e).1

/-- At unit radius the original unshifted signal is completely stationary. -/
theorem constant_base (t : ℝ) : (snapshot 1 t).base = Real.exp (-π) := by
  rw [snapshot_eq one_ne_zero]
  simp [encode,Real.sin_sq_add_cos_sq]

/-- Two shifted preparations expose a nonzero time even in this case. -/
theorem example_record : snapshot 1 (π/6) =
    ⟨Real.exp (-π),Real.exp (-π*3),Real.exp (-π*(2-√3))⟩ := by
  rw [snapshot_eq one_ne_zero,div_one,Real.cos_pi_div_six,Real.sin_pi_div_six,one_mul]
  have s : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have a : (1/2:ℝ)^2 + (√3/2)^2 = 1 := by nlinarith
  have b : (1/2+1:ℝ)^2 + (√3/2)^2 = 3 := by nlinarith
  have c : (1/2:ℝ)^2 + (√3/2-1)^2 = 2-√3 := by nlinarith
  rw [encode,a,b,c,mul_one]

theorem same_phase (l : L ≠ 0) (e : snapshot L t = snapshot L u) :
    ∃ n : ℤ, t - u = n * (2*π*L) := by
  have a := congrArg Record.A e
  have b := congrArg Record.B e
  simp only [snapshot_eq l,A_encode,B_encode,mul_right_inj' l] at a b
  have h : Real.cos (t/L - u/L) = 1 := by
    rw [Real.cos_sub,a,b,← sq,← sq,Real.cos_sq_add_sin_sq]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp h
  rw [← sub_div,eq_div_iff l] at hn
  exact ⟨n,by rw [← hn]; ring⟩

end
end Theory.EinsteinGeometry.NullPacket.Radius
