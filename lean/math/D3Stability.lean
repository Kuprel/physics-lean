import math.D3Regulator

/-!
# Removing the brane-number regulator

Obtain the full square-summable Hilbert space in the strong limit.
At bounded energy the convergence is eventually exact. The first
missing energy is determined sharply by the lightest excitation.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open EnergyMultiplicities OccupationEmbedding Filter Topology
open scoped Classical

variable {N : ℕ} {P : Slot N → Prop} (h : ¬ P 0) (m : ℕ)

def readFinite (h : ¬ P 0) (m : ℕ) (x : States P) : FiniteSpace P m :=
  ⟨fun b => x (strip h m b),(FockSlices.square _).mpr
    (((FockSlices.square _).mp (lp.memℓp x)).comp_injective (strip h m).injective)⟩

def truncate (h : ¬ P 0) (m : ℕ) (x : States P) := regulated h m (readFinite h m x)

theorem truncate_value (x : States P) (a : Index P) :
    truncate h m x a = if a.1 ≤ m then x a else 0 := by
  change fill (strip h m) _ _ = _
  split_ifs with d
  · obtain ⟨b,rfl⟩ := (strip_range h m a).mpr d
    rw [hit]
    rfl
  exact miss _ _ (mt (strip_range h m a).mp d)

theorem truncate_limit (x : States P) :
    Tendsto (fun k => truncate h k x) atTop (𝓝 x) := by
  let f := fun k (a : Index P) => ‖(truncate h k x - x) a‖^2
  have point (a : Index P) : Tendsto (fun k => f k a) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop a.1] with k d
    simp [f,truncate_value,d]
  have bound (k : ℕ) (a : Index P) : ‖f k a‖ ≤ ‖x a‖^2 := by
    by_cases d : a.1 ≤ k <;> simp [f,truncate_value,d]
  have t := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    ((FockSlices.square _).mp (lp.memℓp x)) point (.of_forall bound)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [f,FockSlices.mass,tsum_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using t.sqrt

theorem charge_floor {d : ℕ} (lo : ∀ j, P j → d ≤ j.val) (a : Index P) :
    a.1*d ≤ indexDegree a := by
  rw [← Pattern.total a.2.val,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases e : 0 < a.2.val j
  · exact Nat.mul_le_mul_left _ (lo j (a.2.property j e))
  simp [Nat.eq_zero_of_not_pos e]

theorem exact_below {d p : ℕ} (lo : ∀ j, P j → d ≤ j.val) (b : p < (m+1)*d)
    {x : States P} (hx : x ∈ level (evolution P) p) : truncate h m x = x := by
  apply lp.ext
  funext a
  rw [truncate_value]
  split_ifs with e
  · rfl
  have ne : p < indexDegree a :=
    b.trans_le ((Nat.mul_le_mul_right d (Nat.lt_of_not_ge e)).trans (charge_floor lo a))
  exact (BosonLevels.read_basis x a).symm ▸
    (different (BosonLevels.on_basis indexDegree a) hx
      (Nat.cast_injective.ne ne.ne')).symm

theorem first_missing (j : Slot N) (d : P j) :
    ∃ x ∈ level (evolution P) (↑((m+1)*j.val : ℕ) : ℝ),
      ‖x‖ = 1 ∧ truncate h m x = 0 := by
  let a : Index P := ⟨m+1,Pattern.profile (fun _ => j),by
    intro i e
    obtain ⟨_,rfl⟩ := (Pattern.occupied _ i).mp e
    exact d⟩
  have u : indexDegree a = (m+1)*j.val := by
    change degree (Pattern.profile (fun _ : Fin (m+1) => j)) = _
    simp [degree_list]
  refine ⟨BosonLevels.basis a,by rw [← u]; exact BosonLevels.on_basis _ _,BosonLevels.orthonormal.1 _,?_⟩
  apply lp.ext
  funext c
  rw [truncate_value]
  split_ifs with e
  · have ne : c ≠ a := by
      rintro rfl
      exact Nat.not_succ_le_self _ e
    simp [BosonLevels.basis,DiagonalEnergy.ket,lp.single_apply,ne]
  rfl

end
end Theory.Giant
