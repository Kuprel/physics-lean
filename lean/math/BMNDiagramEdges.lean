import math.BMNDiagramSolution

/-!
# Contracted propagators as products of four normalized bubbles
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology

def pair₁ (r e : ℝ) := bubble 0 1 e*bubble 0 (r+2) e
def pair₂ (r e : ℝ) := bubble 0 1 e*bubble 2 r e
def pair₃ (r e : ℝ) := bubble 0 (r+2) e*bubble 1 r e

def edgeK (r e : ℝ) :=
  (2-6*e)*pair₁ r e + (-1+3*e)*pair₂ r e +
    ((r+6)/2-(r^2+13*r+26)/2*e)*pair₃ r e

def edgeL (r e : ℝ) :=
  (1-(2*r+7)*e)*pair₁ r e + ((r+3)/(r+1)-(7*r+13)/(r+1)*e)*pair₂ r e +
    (-1/(r+1)+(r+3)/(r+1)*e)*pair₃ r e

theorem first_eq {r : ℝ} (hr : 0 ≤ r) :
    (fun e => firstEdge (edges r e) e) =ᶠ[𝓝[>] 0] edgeK r := by
  filter_upwards [moved_eq (x := 0) (y := 1) le_rfl,raised_eq (x := 0) (y := r+2)
    le_rfl (by positivity),raised_eq (y := 0) zero_le_one le_rfl,raised_eq (x := 0) le_rfl zero_le_one,
    moved_eq (y := r) zero_le_one, self_mem_nhdsWithin] with e m f g h k he
  have p : 0 < e := he
  simp only [firstEdge,edges,edgeK,pair₁,pair₂,pair₃,m,f,g,h,k,bubble_swap 1 0]
  field_simp
  ring

theorem second_eq {r : ℝ} (hr : 0 ≤ r) :
    (fun e => secondEdge (edges r e) e (1+r*e)) =ᶠ[𝓝[>] 0] edgeL r := by
  filter_upwards [moved_eq (x := 0) (y := r+2) le_rfl,moved_eq (y := 1) hr,
    raised_eq (x := 0) (y := r+2) le_rfl (by positivity),raised_eq (y := 2) hr (by norm_num),
    self_mem_nhdsWithin] with e m f g h he
  have p : 0 < e := he
  simp only [secondEdge,edges,edgeL,pair₁,pair₂,pair₃,m,f,g,h,bubble_swap r 1,bubble_swap r 2]
  field_simp
  ring

end
end Theory.PlaneWave.Diagram
