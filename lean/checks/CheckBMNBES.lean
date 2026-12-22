import physics.BMNBESIdentification

/-! # Tests of the coupling-dependent dressing phase for one pair -/
namespace CheckBMNBES
set_option autoImplicit false
open Theory.PlaneWave Theory.PlaneWave.BES Filter Topology Real

theorem four_letters :
    Bethe.Cubic 2 1 (fun g => level 2 1 g-2) (336*factor 2^3) ∧
    Tendsto (fun g => (level 2 1 g - Bethe.level 2 1 g 0)/(factor 2*g)^4)
      (𝓝[>] 0) (𝓝 (-288*zetaSum 3)) ∧
    (zetaSum 3 : ℂ) = riemannZeta 3 := by
  have t := level_cubic (J := 2) (n := 1) (by decide) (by decide)
  rw [(Bethe.four_coefficients 0).2.2] at t
  norm_num at t
  exact ⟨t,shortest_shift,by simpa using zeta_identity (p := 3) (by decide)⟩

theorem first_mode :
    Sphere.Response 1 1 (-2) ∧
    Tendsto (fun J : ℕ => J*(level J 1 1-2*√2)) atTop (𝓝 (-2)) := by
  have t := string_test (g := 1) zero_lt_one (n := 1) (by decide)
  norm_num [bulkEnergy,frequency,one_add_one_eq_two] at t
  exact t

theorem halfway :
    ∃! h : ℝ, 0 < h ∧ ∀ g : ℕ → ℝ, Tendsto g atTop (𝓝[>] 0) →
      (Tendsto (fun J => fraction J 1 (g J)) atTop (𝓝 (1/2)) ↔
        Tendsto (fun J => coupling J (g J)) atTop (𝓝 h)) := by
  obtain ⟨h,⟨p,u⟩,_⟩ := calibrate (r := 1/2) ⟨by norm_num,by norm_num⟩
  refine ⟨h,⟨p,fun g a => by rw [← u]; exact identify a (by decide) p.le⟩,?_⟩
  rintro y ⟨q,k⟩
  let g (J : ℕ) := h^2/factor J
  have w : Tendsto g atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have r := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      exact tendsto_const_nhds.div_atTop (r.atTop_div_const (by positivity))
    filter_upwards [eventually_gt_atTop 0] with J j
    exact div_pos (by positivity) (factor_pos j)
  have r : Tendsto (fun J => coupling J (g J)) atTop (𝓝 h) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with J j
    have f := factor_pos j
    have v := coupling_pos j (show 0 < g J from div_pos (by positivity) f)
    have e : coupling J (g J)^2 = h^2 := by
      rw [coupling_sq J (div_pos (sq_pos_of_pos p) f).le]
      exact mul_div_cancel₀ _ f.ne'
    nlinarith
  exact tendsto_nhds_unique ((k g w).mp (by rw [← u]; exact (identify w (by decide) p.le).mpr r)) r

#print axioms gamma_ratio
#print axioms BES.fourier_eq
#print axioms imaginary_zero
#print axioms physical_sheet
#print axioms zhukovsky
#print axioms charge_sum
#print axioms Solution.scattering
#print axioms finite_solution
#print axioms weak_first
#print axioms string_error
#print axioms fourth
#print axioms shift_neg
#print axioms any_particle
#print axioms Family.energy_rate
#print axioms two_limits
#print axioms match_iff
#print axioms curve_strict
#print axioms crossover
#print axioms string_fraction
#print axioms weak_fraction
#print axioms four_letters
#print axioms first_mode
#print axioms halfway

end CheckBMNBES
