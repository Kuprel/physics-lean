import physics.BMNBESCurve
import physics.BMNBESGaugeLimit

/-!
# Uniform relative control of the charge expansion, even for arbitrarily small weights
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

theorem relative_bound : ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ p, |divided h p / curve h| ≤ C := by
  have hW := weakConstant_pos
  have hz := zeta_pos (by decide : 1 < 3)
  have t : ∀ᶠ h in 𝓝[>] (0:ℝ), zetaSum 3 ≤ curve h/h^2 :=
    curve_weak.eventually (le_mem_nhds (by linarith))
  obtain ⟨a,ha,u⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp t
  have hp := curve_pos ha
  refine ⟨max (weakConstant / zetaSum 3) ((weakConstant+1+4*π)/curve a),?_⟩
  intro h hh p
  rw [abs_div,abs_of_pos (curve_pos hh)]
  rcases le_or_gt h a with e|e
  · have b : zetaSum 3 ≤ curve h/h^2 := u (show h ∈ Ioc 0 a from ⟨hh,e⟩)
    have c := (le_div_iff₀ (by positivity : 0 < h^2)).mp b
    apply le_max_of_le_left
    apply (div_le_div_of_nonneg_right (divided_bound h p) (curve_pos hh).le).trans
    rw [div_le_div_iff₀ (curve_pos hh) hz]
    linear_combination weakConstant * c
  apply le_max_of_le_right
  apply (div_le_div_of_nonneg_right (uniform_bound hh.le p) (curve_pos hh).le).trans
  exact div_le_div_of_nonneg_left (by positivity) hp (curve_strict ha hh e).le

variable {ι : Type*} {l : Filter ι} {H X W : ι → ℝ} {x : ℝ}

theorem relative_series (h : ∀ᶠ i in l, 0 < H i) (a : Tendsto X l (𝓝 x))
    (w : Tendsto W l (𝓝 1)) :
    Tendsto (fun i => series (H i) (X i) (W i) / curve (H i)) l (𝓝 (sinc x * sinc (2*x))) := by
  obtain ⟨C,hC⟩ := relative_bound
  let f (p : Pair) := profile x 1 p * (1/2)
  have e : (∑' p, f p) = sinc x * sinc (2*x) := by
    rw [tsum_eq_single (0,0) (fun _ b => by simp [f,profile_zero x b])]
    unfold f
    rw [profile_first]
    ring
  have t := h.mono fun i b => hC _ b
  have b := dominated (d := fun i p => divided (H i) p/curve (H i)) (X := X) (f := f)
    w zero_lt_one t (by
      intro p
      have k := profile_limit a w zero_lt_one p
      by_cases q : p = (0,0)
      · subst p
        apply (k.mul_const (1/2)).congr'
        filter_upwards [h] with i hi
        have v := curve_pos hi
        rw [show divided (H i) (0,0) = curve (H i)/2 by rw [curve]; ring]
        field_simp
      unfold f
      rw [profile_zero x q,zero_mul]
      rw [profile_zero x q] at k
      exact k.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := C)
        (t.mono fun i hi => (Real.norm_eq_abs _).trans_le (hi p))))
  rw [e] at b
  simpa only [series,waveTerm,mul_div_assoc,← tsum_div_const] using b

theorem extra_flat (h : ∀ᶠ i in l, 0 < H i) (a : Tendsto X l (𝓝 x))
    (w : Tendsto W l (𝓝 1)) (hs : sinc x ≠ 0) :
    Tendsto (fun i => extra (H i) (X i) (W i)) l (𝓝 0) := by
  have t := (((ratio_limit w zero_lt_one).const_mul (-2)).div
    ((continuous_sinc.tendsto _).comp a) hs).mul (relative_series h a w)
  simp only [Bethe.ratio,sub_self,zero_div,mul_zero,zero_mul] at t
  have u := t.zero_mul_isBoundedUnder_le (g := fun i => curve (H i))
    (isBoundedUnder_of_eventually_le (a := 1) (h.mono fun i hi => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (curve_pos hi)]
      exact (curve_lt hi).le))
  apply u.congr'
  filter_upwards [h] with i hi
  rw [mul_assoc,div_mul_cancel₀ _ (curve_pos hi).ne']
  rfl

end
end Theory.PlaneWave.BES
