import math.EventSnapshot

/-!
# Conditioning of the single-endpoint inverse

Use the maximum absolute row sum norm. The two margins measure
separation of rotations by the commutator and invertibility of B.
All bounds refer to differences between exact admissible fits.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Set
open scoped Matrix.Norms.Operator

variable {m : ℕ} {M : Screen m}

def Gap (M : Screen m) (s : ℝ) : Prop :=
  ∀ Z : Screen m, Zᵀ = -Z → s*‖Z‖ ≤ ‖M*Z - Z*M‖

def Gain (M : Screen m) (r : ℝ) : Prop :=
  ∀ X : Screen m, r*‖X‖ ≤ ‖M*X‖

theorem Rigid.margin (h : Rigid M) : ∃ s > 0, Gap M s := by
  let S := Metric.sphere (0 : Screen m) 1 ∩ {Z | Zᵀ = -Z}
  have c : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨s,p,b⟩ := c.exists_forall_le' (f := fun Z => ‖M*Z - Z*M‖)
    (by fun_prop) (a := 0) (by
      rintro Z ⟨u,k⟩
      apply norm_pos_iff.mpr
      exact fun e => by simp [h Z k (sub_eq_zero.mp e)] at u)
  refine ⟨s,p,fun Z z => ?_⟩
  by_cases n : Z = 0
  · simp [n]
  have o : 0 < ‖Z‖ := norm_pos_iff.mpr n
  have e : ‖Z‖⁻¹ • Z ∈ S := by
    constructor
    · simp [norm_smul,o.ne']
    · simp [z]
  specialize b _ e
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr o),← div_eq_inv_mul] at b
  exact (le_div_iff₀ o).mp b

theorem gain_inv [NeZero m] (h : IsUnit M) :
    0 < ‖M⁻¹‖⁻¹ ∧ Gain M ‖M⁻¹‖⁻¹ := by
  have p := (isUnit_iff_isUnit_det _).mp h
  have a : M⁻¹ ≠ 0 := by
    intro z
    have e := Matrix.nonsing_inv_mul M p
    rw [z,zero_mul] at e
    exact zero_ne_one e
  have k := norm_pos_iff.mpr a
  refine ⟨inv_pos.mpr k,fun X => ?_⟩
  rw [inv_mul_le_iff₀ k]
  have h := norm_mul_le M⁻¹ (M*X)
  rwa [Matrix.nonsing_inv_mul_cancel_left M X p] at h

structure Close (p q : Record m) (e : ℝ) : Prop where
  A : ‖p.1.A - q.1.A‖ ≤ e
  B : ‖p.1.B - q.1.B‖ ≤ e
  C : ‖p.2.A - q.2.A‖ ≤ e
  D : ‖p.2.B - q.2.B‖ ≤ e

def rotationError (s e : ℝ) (W : Screen m) := 2*e*(1+‖W‖)/(s-2*e)

def forceError (s r e : ℝ) (A W K : Screen m) :=
  (2*(‖A‖+e)*rotationError s e W + e*(2*‖W‖+1+‖K‖))/(r-e)

theorem comm_norm (X Y : Screen m) : ‖X*Y-Y*X‖ ≤ 2*‖X‖*‖Y‖ := by
  exact (norm_sub_le _ _).trans (by linarith only [norm_mul_le X Y,norm_mul_le Y X])

variable {p q : Record m} {e s r : ℝ} {W V K L : Screen m}

theorem Close.spin_error (c : Close p q e) (a : Solves p W) (b : Solves q V)
    (g : Gap p.1.B s) (k : 2*e < s) :
    ‖W-V‖ ≤ rotationError s e W := by
  have ep := (norm_nonneg _).trans c.A
  have l := g (W-V) (by rw [transpose_sub,a.1,b.1]; abel)
  have h : p.1.B*(W-V)-(W-V)*p.1.B =
      ((p.2.B-q.2.B) - (p.1.A-q.1.A)) - ((p.1.B-q.1.B)*V-V*(p.1.B-q.1.B)) := by
    rw [show (p.2.B-q.2.B) - (p.1.A-q.1.A) =
      (p.2.B-p.1.A) - (q.2.B-q.1.A) by abel,a.2,b.2]
    noncomm_ring
  rw [h] at l
  have u := l.trans ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add c.D c.A)) (comm_norm _ _)))
  have m := mul_le_mul_of_nonneg_right c.B (norm_nonneg V)
  have z : ‖V‖ ≤ ‖W‖ + ‖W-V‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le W (W-V)
  rw [rotationError,le_div_iff₀ (sub_pos.mpr k)]
  linarith only [u,m,mul_le_mul_of_nonneg_left z ep]

theorem Close.force_error (c : Close p q e) (a : Solves p W) (b : Solves q V)
    (u : p.1.B*K = p.1.A*W-W*p.1.A-p.2.A)
    (v : q.1.B*L = q.1.A*V-V*q.1.A-q.2.A)
    (g : Gap p.1.B s) (f : Gain p.1.B r) (k : 2*e < s) (j : e < r) :
    ‖K-L‖ ≤ forceError s r e p.1.A W K := by
  have ep := (norm_nonneg _).trans c.A
  have h : p.1.B*(K-L) =
      (p.1.A*(W-V)-(W-V)*p.1.A) + ((p.1.A-q.1.A)*V-V*(p.1.A-q.1.A)) -
      (p.2.A-q.2.A) - (p.1.B-q.1.B)*L := by
    rw [mul_sub,u,sub_mul _ _ L,v]
    noncomm_ring
  have t := f (K-L)
  rw [h] at t
  have y := t.trans ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (comm_norm _ _) (comm_norm _ _))) c.C))
    (norm_mul_le _ _)))
  have n (X Y : Screen m) : ‖Y‖ ≤ ‖X‖ + ‖X-Y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le X (X-Y)
  rw [forceError,le_div_iff₀ (sub_pos.mpr j)]
  have f1 := mul_le_mul c.A (n W V) (norm_nonneg _) ep
  have f2 := mul_le_mul c.B (n K L) (norm_nonneg _) ep
  have f3 := mul_le_mul_of_nonneg_left (c.spin_error a b g k) (show 0 ≤ ‖p.1.A‖ + e by positivity)
  linarith only [f1,f2,f3,y]

end
end Theory.JacobiEvolution.Coupled.Full
