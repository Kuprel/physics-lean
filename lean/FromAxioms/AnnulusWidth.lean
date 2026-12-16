import FromAxioms.ThermalInterval

/-!
# Endpoint regularization of an interval

In the plane of the map f the annulus coordinate is
(z-f(0))/(f(ℓ)-z). Use the two circles of constant modulus that meet
the interval at ε and ℓ-ε in the physical coordinate. The logarithm
of the ratio of their radii is the width. This convention fixes the
cutoff without equating finite-cutoff widths to their leading terms.
-/
namespace FromAxioms.Annulus
open Set Filter Topology Real ThermalInterval
noncomputable section

def radius (f : ℝ → ℝ) (ℓ x : ℝ) := (f x - f 0)/(f ℓ - f x)
def width (f : ℝ → ℝ) (ℓ ε : ℝ) := log (radius f ℓ (ℓ-ε) / radius f ℓ ε)

/-- Each difference has one local factor at each endpoint. -/
structure Endpoints (f d : ℝ → ℝ) where
  scale : ℝ
  factor : ℝ → ℝ
  pos : 0 < scale
  positive : ∀ x, 0 < factor x
  difference : ∀ x y, f x - f y = scale * factor x * factor y * d (x-y)
  zero : d 0 = 0
  unit : HasDerivAt d 1 0
  cont : Continuous d
  mono : StrictMono d

def plane : Endpoints id id where
  scale := 1
  factor := fun _ => 1
  pos := one_pos
  positive := fun _ => one_pos
  difference := by simp
  zero := rfl
  unit := hasDerivAt_id' _
  cont := continuous_id
  mono := strictMono_id

def cylinderMap (β x : ℝ) := exp (2*π*x/β)

def thermal {β : ℝ} (hb : 0 < β) : Endpoints (cylinderMap β) (span β) where
  scale := 2*π/β
  factor := fun x => exp (π*x/β)
  pos := by positivity
  positive := fun _ => exp_pos _
  difference := by
    intro x y
    rw [span,sinh_eq,cylinderMap,cylinderMap]
    calc
      _ = exp (π*x/β)*exp (π*y/β)*(exp (π*(x-y)/β)-exp (-(π*(x-y)/β))) := by
        rw [mul_sub,← exp_add,← exp_add,← exp_add]
        congr 2 <;> ring
      _ = _ := by field_simp
  zero := by simp [span]
  unit := by
    have h := ((Real.hasDerivAt_sinh (π*0/β)).comp 0
      (((hasDerivAt_id' (0:ℝ)).const_mul π).div_const β)).const_mul (β/π)
    simp only [mul_zero,zero_div,cosh_zero,mul_one,one_mul,Function.comp_def] at h
    rw [show β/π*(π/β) = 1 by field_simp] at h
    exact h
  cont := by unfold span; fun_prop
  mono := by
    intro x y h
    unfold span
    exact mul_lt_mul_of_pos_left (sinh_lt_sinh.mpr
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h pi_pos) hb)) (by positivity)

namespace Endpoints
variable {f d : ℝ → ℝ} (E : Endpoints f d) {ℓ ε : ℝ}
include E

theorem dist_pos (h : 0 < ℓ) : 0 < d ℓ := E.zero ▸ E.mono h

theorem ratio (he : 0 < ε) (hl : ε < ℓ) :
    radius f ℓ (ℓ-ε) / radius f ℓ ε = (d (ℓ-ε) / d ε)^2 := by
  have hs := E.pos
  have h0 := E.positive 0
  have h1 := E.positive ℓ
  have h2 := E.positive ε
  have h3 := E.positive (ℓ-ε)
  have h4 := E.dist_pos he
  have h5 := E.dist_pos (sub_pos.mpr hl)
  simp only [radius,E.difference,sub_zero,sub_sub_cancel]
  field_simp

theorem exact_width (he : 0 < ε) (hl : ε < ℓ) :
    width f ℓ ε = 2*log (d (ℓ-ε)/d ε) := by
  rw [width,E.ratio he hl,log_pow]
  norm_num

theorem width_pos (he : 0 < ε) (hl : 2*ε < ℓ) : 0 < width f ℓ ε := by
  rw [E.exact_width he (by linarith)]
  exact mul_pos (by norm_num) (log_pos ((one_lt_div (E.dist_pos he)).mpr
    (E.mono (by linarith))))

theorem error (hl : 0 < ℓ) :
    Tendsto (fun ε => width f ℓ ε - 2*log (d ℓ/ε)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε => d ε/ε) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul,E.zero,div_eq_inv_mul] using! E.unit.tendsto_slope_zero_right
  have hc : Tendsto (fun ε => d (ℓ-ε)) (𝓝[>] 0) (𝓝 (d ℓ)) := by
    have e : Continuous (fun x => d (ℓ-x)) := E.cont.comp (by fun_prop)
    simpa using e.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  have ht := (((hc.log (E.dist_pos hl).ne').sub_const (log (d ℓ))).sub
    (h.log one_ne_zero)).const_mul 2
  rw [log_one,sub_self,sub_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)]
    with ε he hs
  have u : 0 < ε := he
  rw [E.exact_width u hs,log_div (E.dist_pos (sub_pos.mpr hs)).ne' (E.dist_pos u).ne',
    log_div (E.dist_pos hl).ne' u.ne',log_div (E.dist_pos u).ne' u.ne']
  ring

theorem wide (hl : 0 < ℓ) : Tendsto (width f ℓ) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun ε => d ℓ / ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using! tendsto_inv_nhdsGT_zero.const_mul_atTop (E.dist_pos hl)
  have e := ((tendsto_log_atTop.comp h).const_mul_atTop (show (0:ℝ)<2 by norm_num)).atTop_add
    (E.error hl)
  refine e.congr fun ε => ?_
  simp
end Endpoints
end
end FromAxioms.Annulus
