import math.UnsolvedTargets

/-!
# Linear tests of static and time-dependent area vectors

The common regulator fixes a single finite coordinate system for every
union. A time-dependent vector passes every homogeneous inequality valid
on the static set precisely when it can be approximated arbitrarily well
by finite nonnegative mixtures of static vectors.
-/

namespace Theory.AreaCone
open Set Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Limits of finite nonnegative linear combinations, including zero. -/
def generated (S : Set (ι → ℝ)) : ProperCone ℝ (ι → ℝ) :=
  ⟨(PointedCone.hull ℝ S).closure, isClosed_closure⟩

variable {S : Set (ι → ℝ)} {x c : ι → ℝ}

omit [Fintype ι] in
theorem included (hx : x ∈ S) : x ∈ generated S :=
  subset_closure (PointedCone.subset_hull (R := ℝ) hx)

theorem nonnegative (h : ∀ a ∈ S, 0 ≤ ∑ i, c i * a i) (hx : x ∈ generated S) :
    0 ≤ ∑ i, c i * x i := by
  have hc : IsClosed {a : ι → ℝ | 0 ≤ ∑ i, c i * a i} :=
    isClosed_le continuous_const (by fun_prop)
  refine closure_minimal (s := (PointedCone.hull ℝ S : Set (ι → ℝ))) ?_ hc hx
  intro a ha
  obtain ⟨w,hw,hw₀,rfl⟩ := PointedCone.mem_hull_set.mp ha
  change 0 ≤ ∑ i, c i * (∑ b ∈ w.support, w b • b) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun b hb => ?_
  convert mul_nonneg (hw₀ b) (h b (hw hb)) using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- If approximation fails, separation gives explicit coefficients of a
strictly violated area inequality. -/
theorem witness (hx : x ∉ generated S) :
    ∃ c : ι → ℝ, (∀ a ∈ S, 0 ≤ ∑ i, c i * a i) ∧ (∑ i, c i * x i) < 0 := by
  classical
  obtain ⟨f,hf,hx'⟩ := (generated S).hyperplane_separation_point hx
  let c := fun i : ι => f (Pi.single i 1)
  have eq (a : ι → ℝ) : f a = ∑ i, c i * a i := by
    have s : (∑ i, a i • Pi.single i (1 : ℝ)) = a := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = f (∑ i, a i • Pi.single i (1 : ℝ)) := congrArg f s.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  exact ⟨c, fun a ha => eq a ▸ hf a (included ha), (eq x) ▸ hx'⟩

theorem test_iff :
    (∀ c : ι → ℝ, (∀ a ∈ S, 0 ≤ ∑ i, c i * a i) → 0 ≤ ∑ i, c i * x i) ↔
    x ∈ generated S := by
  refine ⟨fun h => by_contra fun hx => ?_, fun hx _ hc => nonnegative hc hx⟩
  obtain ⟨c,hc,neg⟩ := witness hx
  exact neg.not_ge (h c hc)

theorem approximation_iff :
    x ∈ generated S ↔ ∀ ε : ℝ, 0 < ε →
      ∃ w : (ι → ℝ) →₀ ℝ, ↑w.support ⊆ S ∧ (∀ y, 0 ≤ w y) ∧
        dist x (∑ y ∈ w.support, w y • y) < ε := by
  change x ∈ closure (PointedCone.hull ℝ S : Set (ι → ℝ)) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨y,hy,hd⟩ := h ε hε
    obtain ⟨w,h₁,h₂,rfl⟩ := PointedCone.mem_hull_set.mp hy
    exact ⟨w,h₁,h₂,hd⟩
  · intro h ε hε
    obtain ⟨w,h₁,h₂,hw⟩ := h ε hε
    exact ⟨_,PointedCone.mem_hull_set.mpr ⟨w,h₁,h₂,rfl⟩,hw⟩


/-- One inequality needs simultaneous approximations only for its negative
coefficients. All remaining areas may vary below the covariant envelope. -/
theorem of_negative_limits (h : ∀ a ∈ S, 0 ≤ ∑ i, c i * a i)
    (y : ℕ → ι → ℝ) (hy : ∀ k, y k ∈ generated S)
    (hle : ∀ k i, 0 ≤ c i → y k i ≤ x i)
    (hlim : ∀ i, c i < 0 → Tendsto (fun k => y k i) atTop (𝓝 (x i))) :
    0 ≤ ∑ i, c i * x i := by
  let z := fun k i => if c i < 0 then y k i else x i
  have hz (i : ι) : Tendsto (fun k => z k i) atTop (𝓝 (x i)) := by
    by_cases hi : c i < 0
    · simpa only [z, ite_eq_left hi] using hlim i hi
    · simpa only [z, ite_eq_right hi] using (tendsto_const_nhds (x := x i) (f := atTop (α := ℕ)))
  have lim : Tendsto (fun k => ∑ i, c i * z k i) atTop (𝓝 (∑ i, c i * x i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hz i)
  refine ge_of_tendsto lim (Eventually.of_forall fun k => (nonnegative h (hy k)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp [z]
  split_ifs with hi
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hle k i (le_of_not_gt hi)) (le_of_not_gt hi)

/-- A joint near-maximizer for the right-hand side of a static inequality
suffices even when the individual suprema are never attained. -/
theorem of_joint_supremum {σ : Type} (slice : σ → ι → ℝ)
    (hs : ∀ t, slice t ∈ generated S) (hle : ∀ t, slice t ≤ x)
    (h : ∀ a ∈ S, 0 ≤ ∑ i, c i * a i)
    (joint : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ i, c i < 0 → x i - ε < slice t i) :
    0 ≤ ∑ i, c i * x i := by
  choose t ht using fun k : ℕ => joint (1 / ((k : ℝ) + 1)) (by positivity)
  refine of_negative_limits h (slice ∘ t) (fun k => hs (t k))
    (fun k i _ => hle (t k) i) fun i hi => ?_
  have lim := tendsto_const_nhds (x := x i) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    (fun k => (ht k i hi).le) (fun k => hle (t k) i)

/-- U4 for arbitrary static and covariant vector sets at one cutoff. -/
theorem area_iff {n : ℕ} {rt hrt : Set (Fin (2^n - 1) → ℝ)} :
    UnsolvedTargets.areaInequalities (n := n) rt hrt ↔ hrt ⊆ generated rt :=
  ⟨fun h x hx => test_iff.mp fun c hc => h c hc x hx,
    fun h _ hc _ hx => nonnegative hc (h hx)⟩

end
end Theory.AreaCone
