import math.LaplaceInterval

/-!
# Uniqueness of a Laplace measure from discrete observations

The measure can be infinite. Damping by one unit makes every
continuous test of the exponential finite. Continuous ramps then
compare closed half-lines, even with endpoint atoms.
-/
namespace Theory.LaplaceTests
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {F G : ℝ → ℝ} {μ ν : Measure ℝ} {t a b x : ℝ}

open LaplaceCount

theorem Represents.finite_below (r : Represents F μ) (a : ℝ) : μ (Iic a) ≠ ⊤ := by
  have d := (r.finite 1 zero_lt_one).measure_ge_lt_top (exp_pos (-a))
  refine ne_top_of_le_ne_top d.ne (measure_mono ?_)
  intro y v
  change exp (-a) ≤ exp (-1*y)
  rw [neg_one_mul]
  exact exp_le_exp.mpr (neg_le_neg v)

theorem Represents.locally_finite (r : Represents F μ) : IsLocallyFiniteMeasure μ := by
  exact ⟨fun x => ⟨Iic (x+1),ge_mem_nhds (lt_add_one x),lt_top_iff_ne_top.mpr
    (r.finite_below (x+1))⟩⟩

theorem common_tests (r : Represents F μ) (s : Represents G ν)
    (e : ∀ n : ℕ, F (n+1:ℝ) = G (n+1:ℝ)) {f : ℝ → ℝ} (c : Continuous f) :
    heated μ 1 f = heated ν 1 f := by
  apply tendsto_nhds_unique (tendsto_const_nhds (f:=atTop (α:=ℕ)))
  refine MassUV.transfer (A:=fun _ => heated μ 1)
    (Eventually.of_forall fun _ => heated_positive r zero_lt_one)
    (heated_positive s zero_lt_one) (fun n => ?_) c
  simpa only [heated_power r zero_lt_one,heated_power s zero_lt_one,mul_one,e]
    using (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=G (n+1:ℝ)))

theorem compare_below (r : Represents F μ) (s : Represents G ν)
    (e : ∀ n : ℕ, F (n+1:ℝ) = G (n+1:ℝ)) (a : ℝ) : μ (Iic a) ≤ ν (Iic a) := by
  have w : (⋂ y > a, Iic y) = Iic a := by
    ext z
    simp only [mem_iInter,mem_Iic]
    exact ⟨fun h => le_of_not_gt (fun k => by
      obtain ⟨y,u,v⟩ := exists_between k
      exact v.not_ge (h y u)),fun h _ b => h.trans b.le⟩
  have v : Tendsto (fun y => ν (Iic y)) (𝓝[>] a) (𝓝 (ν (Iic a))) := by
    exact w ▸ tendsto_measure_biInter_gt (μ := ν) (s := Iic) (a := a)
      (fun _ _ => nullMeasurableSet_Iic) (fun _ _ _ h => Iic_subset_Iic.mpr h)
      ⟨a+1,lt_add_one _,s.finite_below _⟩
  apply ge_of_tendsto v
  filter_upwards [self_mem_nhdsWithin] with b p
  have q := mem_Ioi.mp p
  have u := (bracket r zero_lt_one q).1
  have j := (bracket s zero_lt_one q).2
  rw [div_one,common_tests r s e (ramp_cont a b)] at u
  rw [div_one] at j
  exact (ENNReal.toReal_le_toReal (r.finite_below _) (s.finite_below _)).mp (u.trans j)

theorem discrete_unique (r : Represents F μ) (s : Represents G ν)
    (e : ∀ n : ℕ, F (n+1:ℝ) = G (n+1:ℝ)) : μ = ν := by
  have k (x : ℝ) : μ (Iic x) = ν (Iic x) := le_antisymm (compare_below r s e x)
    (compare_below s r (fun n => (e n).symm) x)
  apply Measure.ext_of_Ioc' μ ν
  · exact fun _ _ _ => ne_top_of_le_ne_top (r.finite_below _) (measure_mono Ioc_subset_Iic_self)
  intro x y h
  rw [← Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr h.le) nullMeasurableSet_Iic (r.finite_below _),
    measure_sdiff (Iic_subset_Iic.mpr h.le) nullMeasurableSet_Iic (s.finite_below _),k x,k y]

theorem Represents.unique (r : Represents F μ) (s : Represents F ν) : μ = ν :=
  discrete_unique r s (fun _ => rfl)

end
end Theory.LaplaceTests
