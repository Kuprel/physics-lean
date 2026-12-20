import math.ProbabilityWidths

/-!
# Two signed Jacobi solutions from three probabilities

Prepare a packet with or without an input displacement. Compare its
forward evolution to a momentum-shifted copy of the evolved unshifted
packet. The three choices give squared distances to three noncollinear
points, so the signs of both position blocks survive taking probabilities.
-/

namespace Theory.JacobiEvolution.Relational
noncomputable section
open Matrix Weyl Weyl.Model WithLp
open scoped Matrix.Norms.Operator InnerProductSpace Real

/-- One record at an event. The settings are no shift, position shift,
and momentum shift on the input. The output shift stays fixed. -/
structure Record where
  base : ℝ
  position : ℝ
  momentum : ℝ

def cost (p : ℝ) := -Real.log p / π

def Record.A (p : Record) := (1 + cost p.base - cost p.momentum) / 2
def Record.B (p : Record) := (cost p.position - cost p.base - 1) / 2

def encode (a b : ℝ) : Record :=
  ⟨Real.exp (-π * (b^2 + a^2)), Real.exp (-π * ((b+1)^2 + a^2)),
    Real.exp (-π * (b^2 + (a-1)^2))⟩

private theorem cost_exp (x : ℝ) : cost (Real.exp (-π*x)) = x := by
  rw [cost,Real.log_exp]
  field_simp

@[simp] theorem A_encode (a b : ℝ) : (encode a b).A = a := by
  simp only [Record.A,encode,cost_exp]
  ring

@[simp] theorem B_encode (a b : ℝ) : (encode a b).B = b := by
  simp only [Record.B,encode,cost_exp]
  ring

/-- The redundancy check after trilateration. -/
def Record.Valid (p : Record) : Prop :=
  0 < p.base ∧ 0 < p.position ∧ 0 < p.momentum ∧ cost p.base = p.B^2 + p.A^2

theorem Record.valid_iff (p : Record) : p.Valid ↔ encode p.A p.B = p := by
  have inv (x : ℝ) (h : 0 < x) : Real.exp (-π * cost x) = x := by
    rw [cost,show -π * (-Real.log x / π) = Real.log x by field_simp,Real.exp_log h]
  constructor
  · rintro ⟨ha,hb,hc,e⟩
    have b : (p.B+1)^2 + p.A^2 = cost p.position := by
      have g : 2 * p.B = cost p.position - cost p.base - 1 := by unfold Record.B; ring
      linarith
    have a : p.B^2 + (p.A-1)^2 = cost p.momentum := by
      have g : 2 * p.A = 1 + cost p.base - cost p.momentum := by unfold Record.A; ring
      linarith
    rw [encode,← e,b,a,inv _ ha,inv _ hb,inv _ hc]
  · intro h
    suffices ∀ a b, (encode a b).Valid from h ▸ this _ _
    intro a b
    rw [Valid,A_encode,B_encode,encode]
    exact ⟨Real.exp_pos _,Real.exp_pos _,Real.exp_pos _,cost_exp _⟩

def shift (q p : ℝ) : Phase 1 := point (toLp 2 (fun _ => q)) (toLp 2 (fun _ => p))

def kick := point (0 : Axis 1) (toLp 2 (fun _ => (1:ℝ)))

def transition (U : Packet 1 ≃ₗᵢ[ℂ] Packet 1) (z : Phase 1) :=
  let W := (system (Axis 1)).W
  ‖⟪U (W z (packet 1)), W kick (U (packet 1))⟫_ℂ‖ ^ 2

theorem normalized (U : Packet 1 ≃ₗᵢ[ℂ] Packet 1) (z : Phase 1) :
    ‖U ((system (Axis 1)).W z (packet 1))‖ = 1 ∧
      ‖(system (Axis 1)).W kick (U (packet 1))‖ = 1 := by
  simp [packet_unit]

def read (U : Packet 1 ≃ₗᵢ[ℂ] Packet 1) : Record :=
  ⟨transition U (shift 0 0),transition U (shift 1 0),transition U (shift 0 1)⟩

variable (F : Tidal 1) (s t : ℝ)

def A := J F.K s (1,0) t 0 0
def B := J F.K s (0,1) t 0 0

private theorem backward : motion 1 F.cont t s kick = shift (-B F s t) (A F s t) := by
  have h := angular_motion F.cont (r := 1) one_ne_zero t s (toLp 2 (fun _ => 1))
  rw [one_smul,one_smul] at h
  have d : V F.K t (0,1) s = (J F.K s (1,0) t)ᵀ := by
    have w := wronskian F.symm (deviation F.cont s (1,0)) (deviation F.cont t (0,1)) t s
    simpa [J,V,initial F.cont] using w
  have b := reciprocal F.cont F.symm s t
  rw [kick,h,d,← neg_eq_iff_eq_neg.mpr b]
  unfold shift
  congr 1 <;> ext i <;> fin_cases i <;>
    simp [A,B,Matrix.toLpLin_apply,mulVec,dotProduct]

private theorem norm_shift (a b q p : ℝ) :
    ‖-shift q p + shift (-b) a‖^2 = (b+q)^2 + (a-p)^2 := by
  rw [prod_norm_sq_eq_of_L2]
  simp only [shift,point,add_fst,add_snd,neg_fst,neg_snd,toLp_fst,toLp_snd,
    ← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,dotProduct,Fin.sum_univ_one,ofLp_add,ofLp_neg,Pi.add_apply,Pi.neg_apply]
  ring

theorem transition_formula {U : Operators (Packet 1)}
    (h : Quantizes (system (Axis 1)) (motion 1 F.cont) U) (q p : ℝ) :
    transition (U s t) (shift q p) =
      Real.exp (-π * ((B F s t + q)^2 + (A F s t - p)^2)) := by
  let S := system (Axis 1)
  let z := shift q p
  let w := motion 1 F.cont t s kick
  have e : motion 1 F.cont s t w = kick := by
    unfold w
    rw [← (canonical_motion 1 F.cont F.symm).back,LinearEquiv.symm_apply_apply]
  have g := (h.implement s t).matrix_element w (S.W z (packet 1)) (packet 1)
  rw [e] at g
  change ‖⟪U s t (S.W z (packet 1)), S.W kick (U s t (packet 1))⟫_ℂ‖ ^ 2 = _
  rw [g,S.move,S.mul,inner_smul_right,norm_mul,phase_norm,one_mul,packet_gaussian]
  rw [gaussian, Complex.norm_exp, sq, ← Real.exp_add]
  simp only [z,w,backward,norm_shift,← Complex.ofReal_neg,← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  ring

def sample := read (F.propagator s t)

theorem sample_eq : sample F s t = encode (A F s t) (B F s t) := by
  simp only [sample,read,transition_formula F s t F.implements,add_zero,sub_zero,encode]

@[simp] theorem read_A : (sample F s t).A = A F s t := by rw [sample_eq,A_encode]
@[simp] theorem read_B : (sample F s t).B = B F s t := by rw [sample_eq,B_encode]

end
end Theory.JacobiEvolution.Relational
