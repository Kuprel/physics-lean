import math.KMSLimit
import math.StripIntegral

/-! # Moving averages within a bounded KMS strip -/
namespace Theory.KMSLimit
open ModularStrip Complex Filter Topology Set MeasureTheory
noncomputable section

def clamp (z : ℂ) : ℂ := (min (max z.re 0) 1 : ℝ) + z.im * I
def shift (z : ℂ) (s : ℝ) := z + edge s

theorem clamp_mem (z : ℂ) : clamp z ∈ strip := by
  change (clamp z).re ∈ Icc (0 : ℝ) 1
  simp [clamp]

theorem clamp_id {z : ℂ} (hz : z ∈ strip) : clamp z = z := by
  unfold clamp
  rw [max_eq_left (show 0 ≤ z.re from hz.1), min_eq_left (show z.re ≤ 1 from hz.2),
    re_add_im]

theorem shifted {z : ℂ} (hz : z ∈ strip) (s : ℝ) : shift z s ∈ strip := by
  change (shift z s).re ∈ Icc (0:ℝ) 1
  simpa [shift,edge] using (show z.re ∈ Icc (0:ℝ) 1 from hz)

def window (h : ℝ) (f : ℝ → ℂ) (t : ℝ) := h⁻¹ • ∫ s in (0:ℝ)..h, f (t+s)
def smooth (h : ℝ) (F : ℂ → ℂ) (z : ℂ) := h⁻¹ • ∫ s in (0:ℝ)..h, F (shift z s)

theorem smooth_left (h : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    smooth h F (edge t) = window h (fun u => F (edge u)) t := by
  simp [smooth,window,shift,edge,add_mul]

theorem smooth_right (h : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    smooth h F (1+edge t) = window h (fun u => F (1+edge u)) t := by
  simp [smooth,window,shift,edge,add_mul,add_assoc]

theorem smooth_bound {B h : ℝ} {F : ℂ → ℂ} (hh : 0 < h) (b : ∀ z ∈ strip, ‖F z‖ ≤ B)
    (z : ℂ) (hz : z ∈ strip) : ‖smooth h F z‖ ≤ B := by
  rw [smooth,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s _ => b (shift z s) (shifted hz s))) (by positivity : 0 ≤ h⁻¹)).trans ?_
  rw [sub_zero,abs_of_pos hh,mul_comm B,inv_mul_cancel_left₀ hh.ne']

theorem smooth_regular {h : ℝ} {F : ℂ → ℂ} (hh : 0 < h) (u : Regular F) :
    Regular (smooth h F) := by
  obtain ⟨B,b⟩ := u.bound
  let G := fun s z => F (shift (clamp z) s)
  have hc : Continuous (Function.uncurry G) := by
    refine u.cont.comp_continuous (f := fun p : ℝ × ℂ => shift (clamp p.2) p.1)
      (by unfold shift clamp edge; fun_prop) (fun p => shifted (clamp_mem _) _)
  have hd (s : ℝ) : DifferentiableOn ℂ (G s) inside := by
    have hs : MapsTo (fun z => shift z s) inside inside := by
      intro z hz
      change (shift z s).re ∈ Ioo (0:ℝ) 1
      simpa [shift,edge] using (show z.re ∈ Ioo (0:ℝ) 1 from hz)
    refine (u.hol.differentiableOn.comp
      (show DifferentiableOn ℂ (fun z => shift z s) inside by unfold shift; fun_prop) hs).congr ?_
    intro z hz
    simp only [G,clamp_id (subset hz),Function.comp_apply]
  have hi := StripIntegral.regular (μ := volume.restrict (Ioc 0 h)) hc
    (ae_of_all _ hd) (integrableOn_const (C := B) measure_Ioc_lt_top.ne)
    (ae_of_all _ fun s z _ => b _ (shifted (clamp_mem z) s))
  have he : EqOn (smooth h F) (fun z => (h⁻¹:ℝ) • ∫ s in Ioc 0 h, G s z) strip := by
    intro z hz
    simp only [smooth,intervalIntegral.integral_of_le hh.le,G,clamp_id hz]
  refine ⟨⟨(hi.hol.differentiableOn.const_smul h⁻¹).congr (he.mono subset),?_⟩,
    B,smooth_bound hh b⟩
  rw [cl]
  exact (hi.cont.const_smul h⁻¹).congr he

end
end Theory.KMSLimit
