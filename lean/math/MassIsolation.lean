import math.MassLaplace
import math.UnsolvedTargets

/-!
# The spectral part of U26 as an exact long-time test

For positive spectral measures, exponential accuracy along any
unbounded sequence of times forces a genuine gap above the pole.
The same data determine the weight and imply a bound at every time.
The physical bottom of the Hamiltonian is a separate condition.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology

def isolated (μ : Measure ℝ) (m η : ℝ) : Prop :=
  0 < μ {m} ∧ μ {m} ≠ ⊤ ∧ μ (Iio m) = 0 ∧ μ (Ioo m (m+η)) = 0

def fits (μ : Measure ℝ) (m η w C : ℝ) (n : ℕ) : Prop :=
  |value μ m n - w| ≤ C * Real.exp (-η*(n+1:ℝ))

variable {μ : Measure ℝ} {m η w C : ℝ}

theorem remove_atom (h : regular μ) (m : ℝ) (n : ℕ) :
    value μ m n - μ.real {m} = value (μ.restrict {m}ᶜ) m n := by
  unfold value
  rw [← integral_add_compl (measurableSet_singleton m) (h.integrable m n),integral_singleton,
    smul_eq_mul,show weight m n m = 1 by simp [weight],mul_one,add_sub_cancel_left]

theorem fit_iff (h : regular μ) (m η C : ℝ) (n : ℕ) :
    fits μ m η (μ.real {m}) C n ↔ value (μ.restrict {m}ᶜ) (m+η) n ≤ C := by
  rw [fits,remove_atom h,abs_of_nonneg (nonneg _ _ _),shift,neg_mul,Real.exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]

theorem gap_iff (s : μ (Iio m) = 0) :
    μ (Ioo m (m+η)) = 0 ↔ μ.restrict {m}ᶜ (Iio (m+η)) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iio]
  constructor
  · intro g
    refine measure_mono_null ?_ (measure_union_null s g)
    rintro x ⟨hx,hne⟩
    rcases lt_or_gt_of_ne (show x ≠ m from hne) with e|e
    · exact .inl e
    exact .inr ⟨e,hx⟩
  apply measure_mono_null
  exact fun _ hx => ⟨hx.2,hx.1.ne'⟩

theorem identify (h : regular μ) (d : 0 < η) (c : 0 < C)
    (q : ∃ᶠ n in atTop, fits μ m η w C n) :
    μ (Iio m) = 0 ∧ μ.real {m} = w ∧ μ (Ioo m (m+η)) = 0 := by
  have s : μ (Iio m) = 0 := by
    apply support_of_frequent (C := w+C) h
    refine q.mono fun n hn => ?_
    have r : Real.exp (-η*(n+1:ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.le)
        (by positivity))
    have u : value μ m n - w ≤ C*1 := (le_abs_self _).trans
      (hn.trans (mul_le_mul_of_nonneg_left r c.le))
    linarith
  have e : μ.real {m} = w := by
    have a := le_of_tendsto_of_tendsto_of_frequently ((residue h s).sub_const w).abs
      ((decay (neg_neg_of_pos d)).const_mul C) q
    rw [mul_zero] at a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp a)
  refine ⟨s,e,(gap_iff s).mpr ?_⟩
  subst w
  exact support_of_frequent (h.restrict _) (q.mono fun n hn => (fit_iff h m η C n).mp hn)

theorem uniform_of_isolated (h : regular μ) (p : isolated μ m η) :
    0 < μ.real {m} ∧ ∃ C, 0 < C ∧ ∀ n, fits μ m η (μ.real {m}) C n := by
  obtain ⟨a,b,s,g⟩ := p
  let c := value (μ.restrict {m}ᶜ) (m+η) 0
  have z : 0 ≤ c := nonneg _ _ _
  refine ⟨ENNReal.toReal_pos a.ne' b,c+1,by positivity,fun n => (fit_iff h m η _ n).mpr ?_⟩
  exact (bound (h.restrict _) ((gap_iff s).mp g) n).trans (le_add_of_nonneg_right zero_le_one)

theorem isolation_iff (h : regular μ) (d : 0 < η) :
    isolated μ m η ↔ ∃ w C, 0 < w ∧ 0 < C ∧ ∃ᶠ n in atTop, fits μ m η w C n := by
  constructor
  · intro p
    obtain ⟨a,C,c,b⟩ := uniform_of_isolated h p
    exact ⟨_,C,a,c,(Eventually.of_forall b).frequently⟩
  rintro ⟨w,C,a,c,q⟩
  obtain ⟨s,e,g⟩ := identify h d c q
  rw [← e] at a
  obtain ⟨u,v⟩ := ENNReal.toReal_pos_iff.mp a
  exact ⟨u,v.ne,s,g⟩

/-- Exact reformulation for a family with finite positive-time transforms. -/
theorem glueball_iff {M : Type*} (S : M → Set ℝ) (ρ : M → Measure ℝ)
    (h : ∀ i, regular (ρ i)) :
    UnsolvedTargets.lightestScalarGlueball S ρ ↔
      ∃ i m η, 0 < m ∧ 0 < η ∧ 0 ∈ S i ∧ S i ⊆ Ici 0 ∧ IsLeast (S i ∩ Ioi 0) m ∧
        ∃ w C, 0 < w ∧ 0 < C ∧ ∃ᶠ n in atTop, fits (ρ i) m η w C n := by
  constructor
  · rintro ⟨i,m,η,p,d,z,u,l,g⟩
    exact ⟨i,m,η,p,d,z,u,l,(isolation_iff (h i) d).mp g⟩
  rintro ⟨i,m,η,p,d,z,u,l,g⟩
  exact ⟨i,m,η,p,d,z,u,l,(isolation_iff (h i) d).mpr g⟩

end
end Theory.MassLaplace
