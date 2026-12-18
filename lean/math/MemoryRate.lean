import math.MessagePacking
import math.SourceCodingRate

/-!
# Classical data in a quantum memory

For independent letters, the entropy is the sharp exponential rate of
memory dimension. Above it, a classical code in an orthogonal basis works.
Below it, even an arbitrary list of mixed states and a joint measurement
on the full block have success probability tending to zero.
-/
namespace Theory.MessagePacking
noncomputable section
open Matrix ModelOperations QuantumTheory StateCount RegisterRegion
  Schumacher SourceCoding Filter Topology Shannon

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → ℝ} {R : ℝ}
  {F : ℕ → System} {O : Family F}

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ops : Operations V} {N : ℕ}

def basisReader {n : ℕ} (c : Code ops N) (enc : Word D n → Fin N) (dec : Fin N → Word D n) :
    Reader ops (Word D n) (Fin N) :=
  ⟨c.x ∘ enc,fun _ => c.prep _,c.e,c.test,c.normalized,dec⟩

theorem basis_success {n : ℕ} (c : Code ops N) (enc : Word D n → Fin N)
    (dec : Fin N → Word D n) :
    (basisReader c enc dec).success (prob p) = SourceCoding.success p enc dec := by
  refine Finset.sum_congr rfl fun w _ => ?_
  change prob p w * (∑ y with dec y = w, c.e y (c.x (enc w))) = _
  simp only [c.decodes, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

end

def size (R : ℝ) (n : ℕ) := ⌊Real.exp (n * R)⌋₊

theorem above (models : ∀ N, 0 < N → Reconstructed O N)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hr : shannon 1 p < R) :
    ∃ r : ∀ n, Reader (O (size R n)) (Word D n) (Fin (size R n)),
      Tendsto (fun n => (r n).success (prob p)) atTop (𝓝 1) := by
  have hpos : 0 ≤ R := (SourceCoding.entropy_nonneg hp hs).trans hr.le
  have exist (n : ℕ) : Nonempty (Code (O (size R n)) (size R n)) := by
    obtain ⟨_,h⟩ := models (size R n)
      ((Nat.one_le_floor_iff _).mpr (Real.one_le_exp (by positivity)))
    exact full h
  obtain ⟨enc,dec,_,h⟩ := rate_achievable hp hs hr
  refine ⟨fun n => basisReader (Classical.choice (exist n)) (enc n) (dec n),?_⟩
  have g := h.const_sub (1:ℝ)
  rw [sub_zero] at g
  refine g.congr fun n => ?_
  rw [sub_sub_cancel]
  exact (basis_success (Classical.choice (exist n)) (enc n) (dec n)).symm

/-- The strong converse is uniform in the choice of the encoding and
in the number of detector outcomes. -/
theorem below (models : ∀ N, 0 < N → Reconstructed O N)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hr : R < shannon 1 p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < N → (N:ℝ) ≤ Real.exp (n*R) →
      ∀ {Y : Type*} [Fintype Y], ∀ r : Reader (O N) (Word D n) Y, r.success (prob p) < ε := by
  filter_upwards [SourceCoding.converse hp hs hr he] with n hn
  intro N pos small Y _ r
  obtain ⟨_,h⟩ := models N pos
  exact hn r.correct (fun w => (r.interval w).1) (fun w => (r.interval w).2)
    ((r.packing h).trans small)

/-- Entropy is the infimum of achievable rates. This characterization
does not require that the infimum itself is attained. -/
theorem threshold (models : ∀ N, 0 < N → Reconstructed O N)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    IsGLB {R : ℝ | 0 ≤ R ∧ ∃ r : ∀ n, Reader (O (size R n)) (Word D n) (Fin (size R n)),
      Tendsto (fun n => (r n).success (prob p)) atTop (𝓝 1)} (shannon 1 p) := by
  constructor
  · rintro R ⟨pos,r,lim⟩
    by_contra! h
    have u := below models hp hs h (show (0:ℝ) < 1/2 by norm_num)
    obtain ⟨n,ub,lb⟩ := (u.and (lim.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num))).exists
    have hpos : 0 < size R n := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (by positivity))
    exact (ub (size R n) hpos (Nat.floor_le (Real.exp_pos _).le) (r n)).not_ge lb.le
  · intro R h
    by_contra! le
    obtain ⟨s,a,b⟩ := exists_between le
    apply b.not_ge
    exact h (a := s) ⟨(SourceCoding.entropy_nonneg hp hs).trans a.le, above models hp hs a⟩

end
end Theory.MessagePacking
