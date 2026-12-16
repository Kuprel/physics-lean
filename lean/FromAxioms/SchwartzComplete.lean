import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Completeness of the Schwartz test space

Choose a subsequence whose increments have summable derivative bounds
at each order. Smooth summation produces a candidate limit. Passing
to this limit in the original Cauchy estimates recovers every weight.
-/
namespace FromAxioms.SchwartzComplete
open Filter Topology SchwartzMap
open scoped SchwartzMap ContDiff
noncomputable section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {u : ℕ → 𝓢(X,Y)}

theorem close (h : CauchySeq u) (k n : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a : ℕ × ℕ in atTop, SchwartzMap.seminorm ℝ k n (u a.1 - u a.2) < ε := by
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff,
    (schwartz_withSeminorms ℝ X Y).tendsto_nhds] at h
  simpa only [schwartzSeminormFamily_apply,Function.comp_apply,Prod.map,sub_zero] using
    h (k,n) ε p

theorem select (h : CauchySeq u) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ k : ℕ,
      Summable (fun i => SchwartzMap.seminorm ℝ 0 k (u (j (i+1))-u (j i))) := by
  have a (i : ℕ) : ∃ m : ℕ × ℕ, ∀ t ≥ m, ∀ k ∈ Finset.range (i+1),
      SchwartzMap.seminorm ℝ 0 k (u t.1-u t.2) < (1/2:ℝ)^i :=
    eventually_atTop.mp ((Finset.eventually_all _).mpr fun k _ => close h 0 k (by positivity))
  choose m b using a
  let j := fun i => max i ((Finset.range (i+1)).sup (fun n => max (m n).1 (m n).2))
  have q (i n : ℕ) (l : n ≤ i) : max (m n).1 (m n).2 ≤ j i :=
    (Finset.le_sup (f := fun n => max (m n).1 (m n).2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le l))).trans (le_max_right _ _)
  refine ⟨j,tendsto_atTop_mono (fun i => le_max_left _ _) tendsto_id,fun k => ?_⟩
  apply summable_geometric_two.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop k] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg (apply_nonneg _ _)]
  exact (b i (j (i+1),j i) ⟨(le_max_left _ _).trans (q _ i (Nat.le_succ _)),
    (le_max_right _ _).trans (q i i le_rfl)⟩ k (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).le

variable [CompleteSpace Y]

theorem smooth_limit (h : CauchySeq u) :
    ∃ (f : X → Y) (j : ℕ → ℕ), ContDiff ℝ ∞ f ∧ Tendsto j atTop atTop ∧
      ∀ (k : ℕ) (x : X), Tendsto (fun i => iteratedFDeriv ℝ k (u (j i)) x)
        atTop (𝓝 (iteratedFDeriv ℝ k f x)) := by
  obtain ⟨j,t,s⟩ := select h
  let d := fun i => u (j (i+1))-u (j i)
  let v := fun k i => SchwartzMap.seminorm ℝ 0 k (d i)
  have c (i : ℕ) : ContDiff ℝ ∞ (d i) := (d i).smooth ⊤
  have b (k : ℕ) (i : ℕ) (x : X) (_ : (k:ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (d i) x‖ ≤ v k i := norm_iteratedFDeriv_le_seminorm ℝ _ k x
  let g := fun x : X => ∑' i, d i x
  have a : ContDiff ℝ ∞ g := contDiff_tsum c (fun k _ => s k) b
  refine ⟨(u (j 0) : X → Y) + g,j,((u (j 0)).smooth ⊤).add a,t,fun k x => ?_⟩
  have e : iteratedFDeriv ℝ k g x = ∑' i, iteratedFDeriv ℝ k (d i) x :=
    iteratedFDeriv_tsum_apply c (fun n _ => s n) b le_top x
  have w : Summable (fun i => iteratedFDeriv ℝ k (d i) x) :=
    (s k).of_norm_bounded fun i => b k i x le_top
  rw [iteratedFDeriv_add ((u (j 0)).smooth k) (contDiff_infty.mp a k),Pi.add_apply,e]
  refine (w.hasSum.tendsto_sum_nat.const_add (iteratedFDeriv ℝ k (u (j 0)) x)).congr
    (fun n => ?_)
  have f (i : ℕ) : iteratedFDeriv ℝ k (d i) x =
      iteratedFDeriv ℝ k (u (j (i+1))) x - iteratedFDeriv ℝ k (u (j i)) x :=
    iteratedFDeriv_sub_apply ((u _).smooth k).contDiffAt ((u _).smooth k).contDiffAt
  simp_rw [f]
  rw [Finset.sum_range_sub (fun i => iteratedFDeriv ℝ k (u (j i)) x),add_sub_cancel]

theorem converges (h : CauchySeq u) : ∃ f : 𝓢(X,Y), Tendsto u atTop (𝓝 f) := by
  obtain ⟨g,j,a,t,b⟩ := smooth_limit h
  have e (k n : ℕ) (ε : ℝ) (p : 0 < ε) :
      ∀ᶠ i in atTop, ∀ x : X,
        ‖x‖^k * ‖iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n g x‖ ≤ ε := by
    obtain ⟨m,c⟩ := eventually_atTop.mp (close h k n p)
    filter_upwards [eventually_ge_atTop m.1] with i hi
    intro x
    refine le_of_tendsto (((b n x).const_sub (iteratedFDeriv ℝ n (u i) x)).norm.const_mul
      (‖x‖^k)) ?_
    filter_upwards [t.eventually (eventually_ge_atTop m.2)] with r hr
    have l := (le_seminorm ℝ k n (u i - u (j r)) x).trans (c (i,j r) ⟨hi,hr⟩).le
    have q : iteratedFDeriv ℝ n (u i - u (j r) : 𝓢(X,Y)) x =
        iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n (u (j r)) x :=
      iteratedFDeriv_sub_apply ((u _).smooth n).contDiffAt ((u _).smooth n).contDiffAt
    rwa [q] at l
  have r (k n : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    obtain ⟨i,hi⟩ := (e k n 1 zero_lt_one).exists
    refine ⟨1+SchwartzMap.seminorm ℝ k n (u i),fun x => ?_⟩
    apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (iteratedFDeriv ℝ n (u i) x))
      (by positivity : 0 ≤ ‖x‖^k)).trans
    rw [mul_add,norm_sub_rev]
    exact add_le_add (hi x) (le_seminorm ℝ k n (u i) x)
  let f : 𝓢(X,Y) := ⟨g,a,r⟩
  refine ⟨f,((schwartz_withSeminorms ℝ X Y).tendsto_nhds _ _).mpr ?_⟩
  rintro ⟨k,n⟩ ε p
  filter_upwards [e k n (ε/2) (half_pos p)] with i hi
  rw [schwartzSeminormFamily_apply]
  refine lt_of_le_of_lt (seminorm_le_bound ℝ _ _ _ (half_pos p).le ?_) (half_lt_self p)
  intro x
  have q : iteratedFDeriv ℝ n (u i - f : 𝓢(X,Y)) x =
      iteratedFDeriv ℝ n (u i) x - iteratedFDeriv ℝ n g x :=
    iteratedFDeriv_sub_apply ((u i).smooth n).contDiffAt (f.smooth n).contDiffAt
  rw [q]
  exact hi x

theorem complete : CompleteSpace 𝓢(X,Y) := by
  have : (uniformity 𝓢(X,Y)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  exact UniformSpace.complete_of_cauchySeq_tendsto fun _ => converges

end
end FromAxioms.SchwartzComplete
