import FromAxioms.ChiralCharges

/-!
# Inclusive invisible width with active and sterile mixing

All light mass eigenstates are treated as massless. Sum over ordered
neutrino and antineutrino channels, including off-diagonal channels.
A kinematic or experimental cut can remove some of the channels.
-/
namespace FromAxioms.InvisibleMixing
noncomputable section
open Matrix NeutralDecay GaugeMasses
variable {n : ℕ}
abbrev Mix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def sumSq (A : Mix n) := ∑ i, ∑ j, Complex.normSq (A i j)

theorem trace_formula (A : Mix n) : sumSq A = (A * Aᴴ).trace.re := by
  simp [sumSq,Matrix.trace,Matrix.mul_apply,Complex.mul_conj,Complex.re_sum]

theorem invariant (U A : Mix n) (hu : Uᴴ*U = 1) :
    sumSq (Uᴴ*A*U) = sumSq A := by
  have hr := mul_eq_one_comm.mp hu
  rw [trace_formula,trace_formula,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,hr,Matrix.one_mul,
    ← Matrix.mul_assoc A,trace_mul_comm,Matrix.mul_assoc,hr,Matrix.mul_one]

def project (s : Finset (Fin n)) : Mix n :=
  diagonal (fun i => if i ∈ s then 1 else 0)

theorem count (s : Finset (Fin n)) : sumSq (project s) = s.card := by
  simp [sumSq,project,diagonal_apply,apply_ite Complex.normSq]

def accepted (A : Mix n) (ok : Fin n → Fin n → Prop) [DecidableRel ok] :=
  ∑ i, ∑ j, if ok i j then Complex.normSq (A i j) else 0

theorem bound (s : Finset (Fin n)) (U : Mix n) (hu : Uᴴ*U = 1)
    (ok : Fin n → Fin n → Prop) [DecidableRel ok] :
    accepted (Uᴴ * project s * U) ok ≤ s.card := by
  rw [← count,← invariant U _ hu]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    split <;> first | exact le_rfl | exact Complex.normSq_nonneg _

theorem inclusive {g v : ℝ} (hg : 0 < g) (g' : ℝ) (hv : 0 < v)
    (s : Finset (Fin n)) (U : Mix n) (hu : Uᴴ*U = 1) :
    let M := mZ g g' v
    sumSq (Uᴴ * project s * U) * width M (zCharge g g' (1/2) (-(1/2))) =
      s.card * (fermi v * M^3 / (12*Real.sqrt 2*Real.pi)) := by
  dsimp only
  rw [invariant U _ hu,count,(neutrino_width hg g' hv).2]

end
end FromAxioms.InvisibleMixing
