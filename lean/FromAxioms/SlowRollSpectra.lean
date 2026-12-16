import FromAxioms.AdiabaticMode

/-!
# Leading scalar and tensor spectra

Freeze H and ε at the time k = aH, keeping the leading conformal-time
scale factor a = −1/(Hτ). The pump factors in the quadratic scalar
and tensor actions are a M √(2ε) and a M/2 per tensor polarization.
For each, the canonical variable is v = z φ. We check the original
Euler–Lagrange equation and take the frozen limit. The instantaneous
power at the crossing time itself still contains the decaying term.
-/
namespace FromAxioms.SlowRollSpectra
open AdiabaticMode Real Filter Topology
noncomputable section

def epsilon (H Hdot : ℝ) := -Hdot / H^2
def scale (H t : ℝ) := -1/(H*t)
def scalar (M ε : ℝ) := M * √(2*ε)
def tensor (M : ℝ) := M/2

def field (k H c : ℝ) (w : ℝ → ℂ) (t : ℝ) :=
  mode k w t / ((c * scale H t:ℝ):ℂ)

def power (k H c : ℝ) (w : ℝ → ℂ) (t : ℝ) :=
  k^3/(2*π^2) * ‖field k H c w t‖^2

variable {k H M ε t c : ℝ} {w p : ℝ → ℂ}

theorem crosses (hk : 0 < k) (hh : 0 < H) : scale H (-1/k) * H = k := by
  rw [scale]
  field_simp

/-- The quadratic action has kinetic coefficient z² with z = a c. -/
theorem field_equation (h : Incoming k w p) (hh : 0 < H) (hc : 0 < c) (ht : t < 0) :
    HasDerivAt (fun r => ((c * scale H r : ℝ):ℂ)^2 * deriv (field k H c w) r)
      (-((k:ℂ)^2) * ((c * scale H t:ℝ):ℂ)^2 * field k H c w t) t := by
  have hH : (H:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hC : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have eq : field k H c w = fun r : ℝ => (-(H:ℂ)/c) * (r * mode k w r) := by
    funext r
    simp only [field,scale]
    push_cast
    simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg,inv_one]
    ring
  have d (r : ℝ) (hr : r < 0) :
      deriv (field k H c w) r =
        (-(H:ℂ)/c) * (mode k w r + r * velocity k w p r) := by
    rw [eq]
    simpa using! (((hasDerivAt_id' r).ofReal_comp.mul (oscillator h hr).1).const_mul
      (-(H:ℂ)/c)).deriv
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne
  obtain ⟨dv,dp⟩ := oscillator h ht
  have der := (((dv.div ((hasDerivAt_id' t).ofReal_comp.pow 2) (by
    simpa using ht0)).add (dp.div (hasDerivAt_id' t).ofReal_comp ht0)).const_mul
      (-(c:ℂ)/H))
  refine HasDerivAt.congr_of_eventuallyEq (der.congr_deriv ?_) ?_
  swap
  · filter_upwards [gt_mem_nhds ht] with r hr
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne
    simp only [Pi.add_apply,Pi.div_apply,Pi.pow_apply,d r hr,scale]
    push_cast
    field_simp
  · simp only [Pi.pow_apply,field,scale]
    push_cast
    field_simp
    ring

theorem finite_time (h : Incoming k w p) (hk : 0 < k) (hh : 0 < H) (hc : 0 < c)
    (ht : t < 0) :
    power k H c w t = H^2/(4*π^2*c^2) * (1+(k*t)^2) := by
  rw [power,field,norm_div,div_pow,AdiabaticMode.power hk h ht,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,scale]
  have tn := ht.ne
  field_simp
  ring

theorem freeze (h : Incoming k w p) (hk : 0 < k) (hh : 0 < H) (hc : 0 < c) :
    Tendsto (power k H c w) (𝓝[<] 0) (𝓝 (H^2/(4*π^2*c^2))) := by
  have l : Tendsto (fun r : ℝ => r) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e := ((((l.const_mul k).pow 2).const_add 1).const_mul (H^2/(4*π^2*c^2)))
  simp only [mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,mul_one] at e
  exact e.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (finite_time h hk hh hc hr).symm)

/-- Dimensionless curvature power and total tensor power for the two
independent helicities. H and ε are the values at horizon exit. -/
theorem spectra (h : Incoming k w p) (hk : 0 < k) (hh : 0 < H)
    (hm : 0 < M) (he : 0 < ε) :
    Tendsto (power k H (scalar M ε) w) (𝓝[<] 0) (𝓝 (H^2/(8*π^2*ε*M^2))) ∧
    Tendsto (fun r => 2*power k H (tensor M) w r) (𝓝[<] 0) (𝓝 (2*H^2/(π^2*M^2))) := by
  constructor
  · convert freeze h hk hh (show 0 < scalar M ε by unfold scalar; positivity) using 2
    rw [scalar,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  · convert (freeze h hk hh (show 0 < tensor M by unfold tensor; positivity)).const_mul 2 using 2
    unfold tensor
    ring

theorem instant (h : Incoming k w p) (hk : 0 < k) (hh : 0 < H) (hc : 0 < c) :
    power k H c w (-1/k) = 2 * (H^2/(4*π^2*c^2)) := by
  rw [finite_time h hk hh hc (div_neg_of_neg_of_pos (by norm_num) hk),
    mul_div_cancel₀ _ hk.ne']
  ring

end
end FromAxioms.SlowRollSpectra
