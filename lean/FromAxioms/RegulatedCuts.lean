import FromAxioms.HomologyCuts

/-!
# Common interfaces for continuum cuts with a two-point area regulator

Each resolution has a finite nonnegative measure on pairs of bulk
points. The cost of a region is the measure of pairs it separates.
Only the areas of Boolean regroupings must have limits. Neither a fixed
discretization nor convergence of each individual interface is assumed.
The diagonal masses, which can diverge, are discarded before taking a
common subsequence.
-/
namespace FromAxioms.HomologyCuts
open MeasureTheory Filter Set Topology
noncomputable section

variable {V : Type*} [MeasurableSpace V]
def perimeter (μ : Measure (V × V)) (x : V → Bool) :=
  ∫ e, (diff (x e.1) (x e.2) : ℝ) ∂μ

def masses (μ : Measure (V × V)) (p : V → Bits) (i j : Bits) :=
  if i = j then 0 else (μ.map (fun e => (p e.1,p e.2))).real {(i,j)}

theorem masses_nonneg (μ : Measure (V × V)) (p : V → Bits) (i j : Bits) :
    0 ≤ masses μ p i j := by
  unfold masses
  split <;> [exact le_rfl; exact measureReal_nonneg]

theorem aggregate (μ : Measure (V × V)) [IsFiniteMeasure μ] (p : V → Bits)
    (hp : Measurable p) (f : Bits → Bool) :
    perimeter μ (f ∘ p) = cost (masses μ p) f := by
  let g (q : Bits × Bits) := (diff (f q.1) (f q.2) : ℝ)
  let l := fun e : V × V => (p e.1,p e.2)
  have hm : Measurable l := (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
  have hg : Integrable g (μ.map l) := by
    apply Integrable.of_bound (measurable_of_finite g).aestronglyMeasurable 1
    refine Eventually.of_forall fun e => ?_
    simp only [g,diff]
    split <;> simp
  have he := integral_map (μ:=μ) hm.aemeasurable hg.aestronglyMeasurable
  rw [integral_fintype hg,Fintype.sum_prod_type] at he
  refine he.symm.trans ?_
  unfold cost
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [g,diff,h]
  simp only [masses,if_neg h,smul_eq_mul]
  rfl

def isolate (i j : Bits) : Bool := decide (j = i)

theorem dominated {w : Bits → Bits → ℝ} (hn : ∀ i j, 0 ≤ w i j) (hd : ∀ i, w i i = 0)
    (i j : Bits) : w i j ≤ cost w (isolate i) := by
  let f (p q) := w p q * (diff (isolate i p) (isolate i q) : ℝ)
  have hf (p q) : 0 ≤ f p q := mul_nonneg (hn p q) (by positivity)
  have he : w i j = f i j := by
    by_cases h : j = i
    · simp [f,h,hd]
    simp [f,isolate,h,diff]
  rw [he]
  exact (Finset.single_le_sum (f:=f i) (fun q _ => hf i q) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun p => ∑ q, f p q)
      (fun p _ => Finset.sum_nonneg fun q _ => hf p q) (Finset.mem_univ i))

theorem interfaces_of_limit (μ : ℕ → Measure (V × V)) [∀ n, IsFiniteMeasure (μ n)]
    (p : V → Bits) (hp : Measurable p) (A : (Bits → Bool) → ℝ)
    (limit : ∀ f, Tendsto (fun n => perimeter (μ n) (f ∘ p)) atTop (𝓝 (A f))) :
    ∃ w : Bits → Bits → ℝ, (∀ i j, 0 ≤ w i j) ∧ ∀ f, A f = cost w f := by
  let W n := masses (μ n) p
  have ht (f) : Tendsto (fun n => cost (W n) f) atTop (𝓝 (A f)) :=
    (limit f).congr fun n => aggregate (μ n) p hp f
  choose B hb using fun i => (ht (isolate i)).bddAbove_range
  have hw (n : ℕ) : W n ∈ Icc 0 (fun i _ => B i) := by
    refine ⟨masses_nonneg (μ n) p,fun i j => ?_⟩
    exact (dominated (masses_nonneg (μ n) p) (by simp [masses]) i j).trans
      (hb i ⟨n,rfl⟩)
  obtain ⟨w,hw,φ,hφ,conv⟩ := isCompact_Icc.tendsto_subseq hw
  refine ⟨w,hw.1,fun f => ?_⟩
  apply tendsto_nhds_unique ((ht f).comp hφ.tendsto_atTop)
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv i) j).mul_const _
end
end FromAxioms.HomologyCuts
