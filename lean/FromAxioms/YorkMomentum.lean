import FromAxioms.GaussianSplit
import FromAxioms.CutoffForm

/-!
# The radial momentum and the counterterm

`intrinsic` denotes the remaining slice density v(R[h] − 2Λ). It contains
no normal derivatives. After tangential integration by parts its variation
is paired with H, the variation of the induced metric. The radial momentum
is the coefficient of H'. The term −2v/L supplies the local counterterm.
We restore the common action coefficient 1/(16πG) at the end.
-/

namespace FromAxioms.YorkMomentum
noncomputable section
open CutoffForm
open scoped Real

def bulk (intrinsic : ℝ) (h K : Form) := intrinsic - 2 * det K / vol h
def counter (L : ℝ) (h : Form) := -2 * vol h / L
def momentum (h K : Form) := (-1 / vol h) • K
def force (E h K : Form) := E - (det K / vol h ^ 3) • h

def difference (L : ℝ) (h K : Form) := K - L⁻¹ • h
def stress (G L : ℝ) (h K : Form) :=
  (1 / (8*π*G)) • (tr h (difference L h K) • h - difference L h K)

theorem reduction {h : Form} (he : det h < 0) (I : ℝ) (K : Form) :
    I + vol h * ((inv h * mat K).trace^2 - ((inv h * mat K)*(inv h * mat K)).trace) =
      bulk I h K := by
  rw [kinetic he,bulk]
  ring

theorem co_smul (b : ℝ) (h k : Form) : co (b • h) k = b * co h k := by
  simp only [co,Pi.smul_apply,smul_eq_mul]
  ring

theorem co_sub (h k u : Form) : co (h-k) u = co h u - co k u := by
  simp only [co,Pi.sub_apply]
  ring

variable {h K : ℝ → Form} {H V : Form} {I : ℝ → ℝ} {x : ℝ}

theorem co_deriv (dh : HasDerivAt h H x) (dk : HasDerivAt K V x) :
    HasDerivAt (fun y => co (h y) (K y)) (co H (K x) + co (h x) V) x := by
  have d := hasDerivAt_pi.mp dh
  have e := hasDerivAt_pi.mp dk
  exact ((((d 0).fun_mul (e 2)).add ((d 2).fun_mul (e 0))).sub
    (((d 1).const_mul 2).fun_mul (e 1))).congr_deriv (by unfold co; ring)

theorem variation (E : Form) (he : det (h x) < 0)
    (dh : HasDerivAt h H x) (dk : HasDerivAt K ((1/2 : ℝ) • V) x)
    (di : HasDerivAt I (co E H) x) :
    HasDerivAt (fun y => bulk (I y) (h y) (K y))
      (co (force E (h x) (K x)) H + co (momentum (h x) (K x)) V) x := by
  have hv := positive he
  refine (di.sub (((det_rate dk).const_mul 2).fun_div (volume_rate dh he) hv.ne')).congr_deriv ?_
  rw [force,momentum,co_sub,co_smul,co_smul]
  have eq : co (K x) ((1/2:ℝ) • V) = co (K x) V / 2 := by
    simp only [co,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  field_simp
  ring

theorem counter_variation (L : ℝ) (he : det (h x) < 0) (dh : HasDerivAt h H x) :
    HasDerivAt (fun y => counter L (h y)) (co (h x) H / (L * vol (h x))) x := by
  refine (((volume_rate dh he).const_mul (-2)).div_const L).congr_deriv ?_
  ring

theorem trace_reverse {u : Form} (he : det u < 0) (b H : Form) (s : ℝ) :
    pairing u (s • (tr u b • u - b)) H = s * co b H / det u := by
  have hc (a b : Form) : co a b = co b a := by unfold co;ring
  rw [pairing,tr,hc u (s • _),co_smul,co_sub,co_smul,co_self,hc b u]
  simp only [tr,co_smul,co_sub]
  have hd := he.ne
  field_simp
  ring

/-- The boundary stress is read with two raised indices against δh.
There is one factor of two from the stress convention. -/
theorem boundary {u : Form} (he : det u < 0) (k H : Form) (G L : ℝ) :
    (co (momentum u k) H + co u H / (L*vol u)) / (16*π*G) =
      vol u / 2 * pairing u (stress G L u k) H := by
  rw [stress,trace_reverse he,difference,momentum,co_sub,co_smul,co_smul,
    ← neg_neg (det u),← square he]
  have hv := positive he
  have ne : vol u ≠ 0 := hv.ne'
  have heq : vol u * (vol u)⁻¹ ^ 2 = (vol u)⁻¹ := by field_simp
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  ring_nf
  rw [heq]

end
end FromAxioms.YorkMomentum
