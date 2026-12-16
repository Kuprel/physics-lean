import FromAxioms.ComptonPhase

/-!
# Klein–Nishina scattering and the Thomson limit

The natural-unit matrix element is evaluated at the physical outgoing
energy. When units are restored e is the dimensionless rationalized
charge, α = e²/(4π), and the area conversion is (ℏc)².
-/
namespace FromAxioms.Compton
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open Filter Topology MeasureTheory Real PacketScattering

def cross (e m w θ : ℝ) :=
  ((2*π)^4 * phase m w (cos θ) / flux m w) *
    average e m w (outgoing m w (cos θ)) (sin θ) (cos θ)

def law (r x θ : ℝ) := r^2/2 * x^2 * (x + x⁻¹ - sin θ ^ 2)

theorem natural {m w : ℝ} (hm : 0 < m) (hw : 0 < w) (e θ : ℝ) :
    cross e m w θ = law (e^2/(4*π*m)) (ratio m w (cos θ)) θ := by
  obtain ⟨hv,hle,he,hx,_⟩ := central hm hw (cos_le_one θ)
  rw [cross,laboratory hm hw (cos_le_one θ),
    tree_square hm hw hv hle (sin_sq_add_cos_sq θ) he,law,← hx,inv_div]
  ring

def radius (e m ℏ c : ℝ) := e^2/(4*π) * ℏ/(m*c)
def x (m ω ℏ c θ : ℝ) := (1 + ℏ*ω*(1-cos θ)/(m*c^2))⁻¹
def area (e m ω ℏ c θ : ℝ) := (ℏ*c)^2 * cross e (m*c^2) (ℏ*ω) θ

variable {m ω ℏ c : ℝ}

theorem klein_nishina (hm : 0 < m) (hω : 0 < ω) (hℏ : 0 < ℏ) (hc : 0 < c) (e θ : ℝ) :
    area e m ω ℏ c θ = law (radius e m ℏ c) (x m ω ℏ c θ) θ := by
  have hr : ℏ*c*(e^2/(4*π*(m*c^2))) = radius e m ℏ c := by
    rw [radius]
    field_simp
  rw [area,natural (by positivity) (by positivity),← hr,x,law,law,ratio]
  ring

theorem thomson (hm : 0 < m) (hℏ : 0 < ℏ) (hc : 0 < c) (e θ : ℝ) :
    Tendsto (fun ω => area e m ω ℏ c θ) (𝓝[>] 0)
      (𝓝 ((radius e m ℏ c)^2/2 * (1 + cos θ ^ 2))) := by
  have hx : ContinuousAt (fun w => x m w ℏ c θ) 0 := by
    unfold x
    exact ContinuousAt.inv₀ (by fun_prop) (by simp)
  have hx0 : x m 0 ℏ c θ = 1 := by simp [x]
  have h : ContinuousAt (fun w => law (radius e m ℏ c) (x m w ℏ c θ) θ) 0 := by
    unfold law
    exact (continuousAt_const.mul (hx.pow _)).mul
      ((hx.add (hx.inv₀ (by simp [hx0]))).sub continuousAt_const)
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he : law (radius e m ℏ c) (x m 0 ℏ c θ) θ =
      (radius e m ℏ c)^2/2 * (1 + cos θ ^ 2) := by
    rw [law,hx0,inv_one,one_pow,mul_one]
    congr 1
    linarith [sin_sq_add_cos_sq θ]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using
    (klein_nishina hm hw hℏ hc e θ).symm


end
end FromAxioms.Compton
