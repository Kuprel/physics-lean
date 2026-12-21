import math.AbelAnnulus

/-!
# Two spatial integrations of a radial difference

Use the Euclidean plane to integrate in polar coordinates. The factor
of 2π corresponds to two full real spatial axes.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
def plane (f : ℝ → ℝ) (z : ℝ × ℝ) := f (radius z.1 z.2)

theorem norm_plane (f : ℝ → ℝ) (z : ℂ) :
    plane f (Complex.measurableEquivRealProd z) = f ‖z‖ := by
  rw [plane,Complex.measurableEquivRealProd_apply,radius]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg z),Complex.sq_norm,Complex.normSq_apply]
  simp only [sq]

theorem integrable_plane {f : ℝ → ℝ} (i : IntegrableOn (fun x => x * f x) (Ioi 0)) :
    Integrable (plane f) := by
  rw [← Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  simp only [Function.comp_def,norm_plane]
  rw [integrable_fun_norm_addHaar]
  simpa only [Complex.finrank_real_complex,show 2-1 = (1:ℕ) by rfl,pow_one,smul_eq_mul] using i

theorem area (f : ℝ → ℝ) :
    (∫ z, plane f z) = 2 * Real.pi * ∫ x in Ioi (0:ℝ), x * f x := by
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' (plane f)]
  simp_rw [norm_plane]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) f]
  simp only [Complex.finrank_real_complex,Measure.real,Complex.volume_ball,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.coe_toReal,NNReal.coe_real_pi,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1 = (1:ℕ) by rfl,pow_one]
  ring

theorem integrable_even {f : ℝ → ℝ} (e : ∀ x : ℝ, f |x| = f x)
    (i : IntegrableOn f (Ioi 0)) : Integrable f := by
  have h : Integrable (fun x : ℝ => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar]
    simpa using i
  simpa only [Real.norm_eq_abs,e] using h

theorem even_integral {f : ℝ → ℝ} (e : ∀ x : ℝ, f |x| = f x) :
    (∫ x, f x) = 2 * ∫ x in Ioi (0:ℝ), f x := by
  simpa only [e] using integral_comp_abs (f := f)

variable {F : ℝ → ℝ} {a b : ℝ} (c : Profile F)
include c

theorem Profile.integrable_diff (p : 0 < a) (l : a ≤ b) : Integrable (diff F a b) := by
  have h := c.drop_cont p (p.trans_le l)
  apply integrable_even (Profile.drop_even F a b)
  have i : IntegrableOn (diff F a b) (Ioc 0 1) := h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (diff F a b) (Ioi 1) := by
    refine ((c.radial_integral p l).1.mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' h.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have g := c.drop_pos p l x
    rw [Real.norm_of_nonneg g]
    exact le_mul_of_one_le_left g (le_of_lt hx)
  exact (i.union j).mono_set (fun x hx => by
    rcases le_or_gt x 1 with h'|h'
    · exact .inl ⟨hx,h'⟩
    exact .inr h')

theorem Profile.double (p : 0 < a) (l : a ≤ b) :
    Integrable (plane (diff F a b)) ∧
    (∫ z, plane (diff F a b) z) = 2 * Real.pi * ∫ u in a..b, u * F u := by
  obtain ⟨i,h⟩ := c.radial_integral p l
  exact ⟨integrable_plane i,(area _).trans (congrArg (2 * Real.pi * ·) h)⟩

end
end Theory.RadialTrace
