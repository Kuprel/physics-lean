import math.DampedCoverage
import math.DampedSingle
import math.EnergyLeading

/-!
# The reduced law of a pure mass

There is an atom of known size at each positive input mass.
Every other contribution is absolutely continuous. At zero mass
the atom coefficient vanishes.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem amplitude_nonneg (m : ℝ) : 0 ≤ amplitude m :=
  mul_nonneg (by positivity) (MassProfile.nonneg _ _)

theorem wave_edge (h : 0 ≤ m) (r : Represents (wave m) ν) :
    ν (Iio t) = 0 ↔ t ≤ m := by
  simpa only [particle_rate h] using
    (threshold (m:=t) (sixth_particle h) (particle_law h) r)

theorem wave_atom (h : 0 ≤ m) (r : Represents (wave m) ν) :
    ν {m} = ENNReal.ofReal (amplitude m) := by
  have w := atom (sixth_particle h) (particle_law h) r
  rw [residueAt,particle_rate h,measureReal_def,measureReal_def,Measure.dirac_apply'
    _ (measurableSet_singleton _),indicator_of_mem (mem_singleton _),Pi.one_apply,ENNReal.toReal_one,one_mul] at w
  have v := ne_top_of_le_ne_top (r.finite_below m)
    (measure_mono (show ({m} : Set ℝ) ⊆ Iic m from singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)))
  rw [amplitude,← w,ENNReal.ofReal_toReal v]

theorem single_eq (h : 0 ≤ m) (r : Represents (wave m) ν) :
    weighted ν (shiftedSquare m) = ν ∗ linear (35/4) := by
  have b := MassLaplace.supported.mp ((wave_edge h r).mpr le_rfl)
  apply (squared r h b).unique
  have w := r.convolution (linear_transform (by norm_num : (0:ℝ) ≤ 35/4))
  refine ⟨w.support,w.finite,fun t p => ?_⟩
  have e := second_eq (A:=particle m h) r p
  rw [forceExcess,particle_rate h,show (particle m h).L t = m^2*(particle m h).Y t from rfl,
    sub_self,mul_zero,zero_add] at e
  exact e.trans (w.value _ p)

theorem wave_null (h : 0 ≤ m) (r : Represents (wave m) ν)
    (s : MeasurableSet B) (z : volume B = 0) : ν (B \ {m}) = 0 := by
  have u : weighted ν (shiftedSquare m) B = 0 := by
    rw [single_eq h r]
    exact (continuum_null (by norm_num : (0:ℝ) < 35/4) s
      (fun _ => wave_edge h r)).mpr (measure_mono_null inter_subset_left z)
  have j := (withDensity_apply_eq_zero
    (show Measurable (fun x => ENNReal.ofReal (shiftedSquare m x)) by
      unfold shiftedSquare; fun_prop)).mp u
  apply measure_mono_null (t:=Iio m ∪ ({x | ENNReal.ofReal (shiftedSquare m x) ≠ 0} ∩ B))
    _ (measure_union_null ((wave_edge h r).mpr le_rfl) j)
  intro x b
  rcases lt_or_ge x m with q|q
  · exact Or.inl q
  have p : m < x := lt_of_le_of_ne q (Ne.symm b.2)
  exact Or.inr ⟨(ENNReal.ofReal_pos.mpr
    (sub_pos.mpr (pow_lt_pow_left₀ p h (by decide : (2:ℕ) ≠ 0)))).ne',b.1⟩

theorem wave_on_null (h : 0 ≤ m) (r : Represents (wave m) ν)
    (s : MeasurableSet B) (z : volume B = 0) :
    ν B = B.indicator (fun x => ENNReal.ofReal (amplitude x)) m := by
  have w := wave_null h r s z
  by_cases p : m ∈ B
  · rw [indicator_of_mem p,← wave_atom h r]
    exact le_antisymm (calc
      _ ≤ ν (B \ {m} ∪ {m}) := measure_mono (by intro x u; by_cases e : x = m <;> simp [e,u])
      _ ≤ _ := (measure_union_le _ _).trans (by rw [w,zero_add]))
      (measure_mono (singleton_subset_iff.mpr p))
  rw [indicator_of_notMem p]
  exact measure_mono_null (t:=B \ {m}) (fun x v => ⟨v,fun e => p ((mem_singleton_iff.mp e) ▸ v)⟩) w

end
end Theory.DampedRadial
