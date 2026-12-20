import math.EventAtlas
import math.EventBorn

/-!
# A compact four-dimensional test space

The model used to manufacture the table is a product of four circles.
The recovered manifold cannot have a single global chart into any
nontrivial real normed space. Stereographic formulas are used here
only to verify the finite reading test.
-/

namespace Theory.EventGeometry.Torus
noncomputable section
open Filter Topology Set
open scoped ContDiff

def unit : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 = 1}
abbrev Circle := ↥unit
abbrev Events := Fin 4 → Circle

theorem compact : IsCompact unit := by
  apply (isCompact_Icc (a := ((-1:ℝ),(-1:ℝ))) (b := (1,1))).of_isClosed_subset
  · exact isClosed_eq (by fun_prop : Continuous (fun x : ℝ × ℝ => x.1^2 + x.2^2)) continuous_const
  · rintro ⟨x,y⟩ h
    change x^2+y^2 = 1 at h
    change (-1 ≤ x ∧ -1 ≤ y) ∧ x ≤ 1 ∧ y ≤ 1
    constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

instance : CompactSpace Circle := isCompact_iff_compactSpace.mp compact

def north : Circle := ⟨(1,0),by norm_num [unit]⟩
instance : Inhabited Circle := ⟨north⟩

def dot (p q : Circle) : ℝ := p.val.1*q.val.1 + p.val.2*q.val.2

def det (p q : Circle) : ℝ := p.val.1*q.val.2 - p.val.2*q.val.1

def chord (p q : Circle) : ℝ := (p.val.1 - q.val.1)^2 + (p.val.2 - q.val.2)^2

theorem radius (p : Circle) : p.val.1^2 + p.val.2^2 = 1 := p.property

@[simp] theorem dot_self (p : Circle) : dot p p = 1 := by simpa [dot,sq] using radius p

@[simp] theorem det_self (p : Circle) : det p p = 0 := by unfold det; ring

theorem chord_dot (p q : Circle) : chord p q = 2 - 2*dot p q := by
  unfold chord dot
  linarith [radius p,radius q]

theorem circle_sum (p q : Circle) : dot p q ^ 2 + det p q ^ 2 = 1 := by
  calc
    _ = (p.val.1^2+p.val.2^2)*(q.val.1^2+q.val.2^2) := by unfold dot det; ring
    _ = _ := by rw [radius,radius,one_mul]

def cosPart (t : ℝ) := (1-t^2)/(1+t^2)
def sinPart (t : ℝ) := 2*t/(1+t^2)

theorem denom (t : ℝ) : 0 < 1+t^2 := by positivity

theorem identity (t : ℝ) : cosPart t ^ 2 + sinPart t ^ 2 = 1 := by
  unfold cosPart sinPart
  have d := (denom t).ne'
  field_simp
  ring

def rotate (p : Circle) (t : ℝ) : Circle :=
  ⟨(cosPart t * p.val.1 - sinPart t * p.val.2,
    cosPart t * p.val.2 + sinPart t * p.val.1),by
    change (cosPart t * p.val.1 - sinPart t * p.val.2)^2 +
      (cosPart t * p.val.2 + sinPart t * p.val.1)^2 = 1
    calc
      _ = (cosPart t ^ 2 + sinPart t ^ 2) * (p.val.1^2+p.val.2^2) := by ring
      _ = _ := by rw [identity,radius,one_mul]⟩

theorem dot_rotate (p : Circle) (t : ℝ) : dot p (rotate p t) = cosPart t := by
  simp only [dot,rotate]
  linear_combination cosPart t * radius p

theorem det_rotate (p : Circle) (t : ℝ) : det p (rotate p t) = sinPart t := by
  simp only [det,rotate]
  linear_combination sinPart t * radius p

def project (p q : Circle) := det p q / (1 + dot p q)

theorem project_rotate (p : Circle) (t : ℝ) : project p (rotate p t) = t := by
  rw [project,dot_rotate,det_rotate]
  have d := (denom t).ne'
  rw [cosPart,sinPart,show 1 + (1-t^2)/(1+t^2) = 2/(1+t^2) by field_simp; ring]
  field_simp

theorem rotate_project (p q : Circle) (h : 1 + dot p q ≠ 0) : rotate p (project p q) = q := by
  have r := circle_sum p q
  have e : 1 + project p q ^ 2 = 2 / (1 + dot p q) := by
    rw [project]
    field_simp
    nlinarith
  have c : cosPart (project p q) = dot p q := by
    rw [cosPart,e,project]
    field_simp
    nlinarith
  have s : sinPart (project p q) = det p q := by
    rw [sinPart,e,project]
    field_simp
  apply Subtype.ext
  apply Prod.ext <;> simp only [rotate,c,s,dot,det]
  · linear_combination q.val.1 * radius p
  · linear_combination q.val.2 * radius p

theorem chord_rotate (p : Circle) (t : ℝ) :
    chord (rotate p t) p = 4*t^2/(1+t^2) := by
  rw [chord_dot,show dot (rotate p t) p = dot p (rotate p t) from by unfold dot; ring,
    dot_rotate,cosPart]
  have d := (denom t).ne'
  field_simp
  ring

end
end Theory.EventGeometry.Torus
