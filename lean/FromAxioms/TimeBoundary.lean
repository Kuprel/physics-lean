import FromAxioms.TimeTransport

/-!
# Tempered vector boundary on products of spacetime tests

The limit is continuous multilinear in all the tests. It also commutes
with variation of a parameter when the bounds are uniform and the
positive-depth integrals depend continuously on that parameter.
-/
namespace FromAxioms.TimeKernel
open SectionDecay SectionTransport
open MeasureTheory Filter Topology Complex
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {W : Kernel k E} {v : Times k} {y : ℝ}

def edge (W : Kernel k E) (F : Tests k) := limUnder (𝓝[>] (0:ℝ)) (J W F)

theorem convergence (h : Family W v) :
    VectorEdge.Rate (J W) (edge W) ∧
    ∀ F, Tendsto (J W F) (𝓝[>] 0) (𝓝 (edge W F)) := by
  obtain ⟨d,b⟩ := control h
  obtain ⟨L,a,p⟩ := VectorEdge.limit b (fun i => I * v i) P continuous_P (transport h)
  have e : edge W = L := funext fun F => (p F).limUnder_eq
  rw [e]
  exact ⟨a,p⟩

theorem edge_continuous (h : Family W v) : Continuous (edge W) :=
  (convergence h).1.continuous fun _ p u => continuous h p (u.trans one_le_two)

theorem q_update [DecidableEq (Fin k)] (t : Times k) (F : Tests k) (i : Fin k) (x : BulkDistribution.Test) :
    q t (Function.update F i x) =
      Function.update (q t F) i (SliceMaps.restrict (t i) x) := by
  funext j
  by_cases h : j = i
  · subst j; simp [q]
  simp [q,h]

omit [CompleteSpace E] in
theorem J_add [DecidableEq (Fin k)] (h : Family W v) (p : 0 < y) (u : y ≤ 2) (F : Tests k) (i : Fin k)
    (x z : BulkDistribution.Test) :
    J W (Function.update F i (x+z)) y =
      J W (Function.update F i x) y + J W (Function.update F i z) y := by
  unfold J
  rw [← integral_add (integrable h _ p u) (integrable h _ p u)]
  congr 1
  funext t
  rw [q_update,q_update,q_update,map_add,ContinuousMultilinearMap.map_update_add]

omit [CompleteSpace E] in
theorem J_smul [DecidableEq (Fin k)] (F : Tests k) (i : Fin k) (a : ℝ) (x : BulkDistribution.Test) (y : ℝ) :
    J W (Function.update F i (a • x)) y = a • J W (Function.update F i x) y := by
  unfold J
  rw [← integral_smul]
  congr 1
  funext t
  rw [q_update,q_update,map_smul,ContinuousMultilinearMap.map_update_smul]

def boundary (h : Family W v) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => BulkDistribution.Test) E where
  toFun := edge W
  cont := edge_continuous h
  map_update_add' := by
    intro _ F i x z
    have l := (convergence h).2
    refine tendsto_nhds_unique (l _) (((l _).add (l _)).congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_two : (0:ℝ) < 2)] with y hy
    exact (J_add h hy.1 hy.2 F i x z).symm
  map_update_smul' := by
    intro _ F i a x
    have l := (convergence h).2
    exact tendsto_nhds_unique (l _) (((l _).const_smul a).congr fun y =>
      (J_smul F i a x y).symm)

variable {X : Type*} [TopologicalSpace X] {U : X → Kernel k E}

/-- A common polynomial bound controls a moving family all the way to the boundary. -/
theorem parameter (h : ∀ x, Family (U x) v)
    {d : ℕ} {B : ℝ} (b : 0 ≤ B) (l : ∀ x, Bound (U x) d B)
    (c : ∀ y, 0 < y → y ≤ 1 → Continuous (fun x : X × Tests k => J (U x.1) x.2 y)) :
    let f := fun x : X × Tests k => J (U x.1) x.2
    let g := fun x : X × Tests k => edge (U x.1) x.2
    VectorEdge.Rate f g ∧ Continuous g := by
  intro f g
  have a : VectorEdge.Control f d := by
    refine ⟨fun x => (∫ t : Times k, tail t) * A d B 0 x.2,
      continuous_const.mul ((continuous_A _ _ _).comp continuous_snd),fun x =>
      ⟨mul_nonneg (integral_nonneg tail_nonneg) (A_nonneg _ b le_rfl _),fun y p u => ?_⟩⟩
    have e := u.trans one_le_two
    change ‖∫ t, U x.1 t y (q t x.2)‖ * _ ≤ _
    refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_pos p d).le).trans ?_
    dsimp only
    rw [← integral_mul_const,← integral_mul_const]
    exact integral_mono ((integrable (h x.1) x.2 p e).norm.mul_const _)
      (SectionDecay.integrable.mul_const _) fun t => centered (l x.1) b t x.2 p e
  obtain ⟨L,r,w⟩ := VectorEdge.limit a (fun i => I * v i)
    (fun i x => (x.1,P i x.2)) (fun i => continuous_fst.prodMk ((continuous_P i).comp continuous_snd))
    (fun x => transport (h x.1) x.2)
  have e : g = L := funext fun x => (w x).limUnder_eq
  rw [e]
  exact ⟨r,r.continuous c⟩

end
end FromAxioms.TimeKernel
