import math.BMNDiagramMaster
import math.BMNDiagramTriangle

/-!
# Cancellation of the higher poles in the two four-loop subtractions
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open BES Filter Topology

/-- In units of the fourth power of the elementary bubble, with
unit external momentum. The coefficients are those of C.1 in
arXiv:0705.0321. No power series is part of the definition. -/
def subA (M : ℝ → ℝ) (e : ℝ) :=
  (-4)*fourA e + graph 0 M e + 3*bubble 1 1 e + 4*(bubble 0 1 e*bubble 0 1 e) -
    6*bubble 0 1 e + 1

def subB (M N : ℝ → ℝ) (e : ℝ) :=
  (-4)*graph 1 N e + 3*graph 0 M e + bubble 1 1 e + 2*(bubble 0 1 e*bubble 0 1 e) -
    2*bubble 0 1 e

variable {M N : ℝ → ℝ} {m n : ℝ}

theorem subA_cubic (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) :
    Cubic (subA M) 0 0 0 (-2-10*zetaSum 3+2*m) := by
  have a := ((fourA_cubic.scale (-4)).plus (graph_zero hm)).plus (bubble11.scale 3)
  have b := (a.plus ((bubble01.times bubble01).scale 4)).minus (bubble01.scale 6)
  apply (b.plus (Cubic.const 1)).coeffs <;> ring

theorem subB_cubic (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) (hn : Tendsto N (𝓝[>] 0) (𝓝 n)) :
    Cubic (subB M N) 0 0 0 (5+6*zetaSum 3+6*m-8*n) := by
  have a := (((graph_one hn).scale (-4)).plus ((graph_zero hm).scale 3)).plus bubble11
  apply ((a.plus ((bubble01.times bubble01).scale 2)).minus (bubble01.scale 2)).coeffs <;> ring

def residue (f : ℝ → ℝ) (e : ℝ) := 2*e*line 1 1 e^4*f e

theorem residue_limit {f : ℝ → ℝ} {d : ℝ} (h : Cubic f 0 0 0 d) :
    Tendsto (residue f) (𝓝[>] 0) (𝓝 (2*d)) := by
  have u := ((pole.pow 4).const_mul 2).mul h.ratio
  rw [one_pow,mul_one] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have p : 0 < e := he
  unfold residue
  field_simp

def maximal (M N : ℝ → ℝ) (e : ℝ) := residue (subA M) e + residue (subB M N) e

theorem maximal_limit (hm : Tendsto M (𝓝[>] 0) (𝓝 m)) (hn : Tendsto N (𝓝[>] 0) (𝓝 n)) :
    Tendsto (maximal M N) (𝓝[>] 0) (𝓝 (6-8*zetaSum 3+16*(m-n))) := by
  have v := (residue_limit (subA_cubic hm)).add (residue_limit (subB_cubic hm hn))
  convert! v using 2
  ring

end
end Theory.PlaneWave.Diagram
