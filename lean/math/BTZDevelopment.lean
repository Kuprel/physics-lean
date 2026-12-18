import math.BTZTransport
import math.BTZ

/-!
# Pulling the ambient quadratic form back along the two chiral flows
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

def E : Mat := !![0,1;0,0]
def base (r : ℝ) : SL := ⟨!![1,r;0,1], by simp [Matrix.det_fin_two]⟩

theorem base_eq (r : ℝ) : (base r).val = 1 + r • E := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E,base]

def develop (a b t r x : ℝ) : SL := step a (t+x) * base r * step b (t-x)

theorem translate (a b t r x u v : ℝ) :
    develop a b (t+u) r (x+v) =
    step a (u+v) * develop a b t r x * step b (u-v) := by
  rw [develop,develop, show t+u+(x+v) = u+v+(t+x) by ring,
    show t+u-(x+v) = t-x+(u-v) by ring,step_add a (u+v) (t+x),step_add b (t-x) (u-v)]
  simp only [mul_assoc]

/-- The deck shift is a two-sided AdS isometry. -/
theorem equivariant (a b t r x s : ℝ) :
    develop a b t r (x+s) = orbit (hill a) (hill b) (develop a b t r x) s := by
  simpa only [add_zero,zero_add,zero_sub,orbit,act,step,flow_inv] using translate a b t r x 0 s

theorem base_diff (r : ℝ) : HasDerivAt (fun y => (base y).val) E r := by
  simp_rw [base_eq]
  simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const E).const_add (1:Mat)

def body (a b r u w v : ℝ) : Mat :=
  (u+v) • ((hill a).val * (base r).val) + w • E +
    (u-v) • ((base r).val * (hill b).val)

def velocity (a b t r x u w v : ℝ) :=
  (step a (t+x)).val * body a b r u w v * (step b (t-x)).val

theorem develop_diff (a b : ℝ) {t r x : ℝ → ℝ} {s u w v : ℝ}
    (ht : HasDerivAt t u s) (hr : HasDerivAt r w s) (hx : HasDerivAt x v s) :
    HasDerivAt (fun y => (develop a b (t y) (r y) (x y)).val)
      (velocity a b (t s) (r s) (x s) u w v) s := by
  have da := (step_right a ((t+x) s)).scomp s (ht.add hx)
  have db := (step_left b ((t-x) s)).scomp s (ht.sub hx)
  have dn := (base_diff (r s)).scomp s hr
  refine ((da.fun_mul dn).fun_mul db).congr_deriv ?_
  simp [velocity,body,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

def line (a b r u w v : ℝ) : ℝ :=
  (2*(a+b)-r^2)*u^2 + 2*u*w + 2*(a-b)*u*v + r^2*v^2

theorem induced (a b t r x u w v : ℝ) :
    -(velocity a b t r x u w v).det = line a b r u w v := by
  rw [velocity,Matrix.det_mul,Matrix.det_mul,(step a (t+x)).property,
    (step b (t-x)).property,one_mul,mul_one]
  simp [line,body,hill,base,E,Matrix.det_fin_two]
  ring

/-- Radius read from the norm of the continuous angular orbit. -/
def angularSq (a b : ℝ) (X : SL) : ℝ :=
  -((hill a).val * X.val - X.val * (hill b).val).det

theorem angular_norm (a b t r x : ℝ) : angularSq a b (develop a b t r x) = r^2 := by
  have h := develop_diff a b (hasDerivAt_const (0:ℝ) t) (hasDerivAt_const (0:ℝ) r)
    ((hasDerivAt_id' (0:ℝ)).const_add x)
  simp only [equivariant,add_zero] at h
  rw [angularSq, ← h.unique (infinitesimal (hill a) (hill b) (develop a b t r x)),induced]
  simp [line]

/-- Dimensionless chiral coefficients in the BTZ mass and orientation conventions. -/
def left (L G M J : ℝ) := 2*G*M - 2*G*J/L
def right (L G M J : ℝ) := 2*G*M + 2*G*J/L

/-- The logarithmic radial differential is w, so dr = r w.
Both Killing coordinates have their original BTZ normalizations. -/
theorem pullback {L : ℝ} (hL : 0 < L) (G M J t r x u w v : ℝ) :
    -L^2 * (velocity (left L G M J) (right L G M J)
        (t/L) (r/L) x (u/L) (r*w/L) v).det =
      BTZ.normSq L G M J r ![u,w,v] := by
  rw [neg_mul, ← mul_neg,induced]
  simp [BTZ.normSq,BTZ.metric,dotProduct,Matrix.mulVec,Fin.sum_univ_three,line,left,right]
  field_simp
  ring

/-- The two constants in the transported frame are uniquely read
from the time and mixed coefficients of the induced metric. -/
theorem read_charges {L : ℝ} (hL : 0 < L) (G M J r a b : ℝ)
    (h : ∀ u v, L^2 * line a b (r/L) (u/L) 0 v = BTZ.normSq L G M J r ![u,0,v]) :
    a = left L G M J ∧ b = right L G M J := by
  have e := h 1 0
  have f := h 1 1
  simp [BTZ.normSq,BTZ.metric,dotProduct,Matrix.mulVec,Fin.sum_univ_three,line] at e f
  have k : a+b = 4*G*M := by
    field_simp at e
    apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
    linarith
  have j : L*(a-b) = -(4*G*J) := by
    field_simp at f
    apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
    linarith only [f, congrArg (L^2 * ·) k]
  unfold left right
  constructor <;> field_simp <;> nlinarith [congrArg (L*·) k]

end
end Theory.BTZQuotient
