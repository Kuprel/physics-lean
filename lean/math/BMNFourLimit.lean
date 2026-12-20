import math.BMNFourCancellation

/-!
# The fourth-order energy shift on every true particle branch
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Matrix Filter Topology Set
variable {J n : ℕ} {β δ : ℝ} {f : ℝ → ℝ}

theorem slope_limit (hn : 0 < n) (h : 2*n ≤ J) :
    Tendsto (fun g => slope J g (Bethe.branchRoot J n 0 g))
      (𝓝[>] 0) (𝓝 (eigen (angle J n))) := by
  have p := (Bethe.level_weak hn h (left_mem_Icc.mpr zero_le_one)).1.div_const (factor J)
  rw [← Comparison.factor_eigen,mul_div_cancel_left₀ _ (factor_pos (by omega)).ne'] at p
  apply p.congr
  intro g
  rw [div_div,mul_comm g]
  rfl

abbrev Params := ℝ × ℝ × ℝ

def data (J n : ℕ) (g : ℝ) : Params :=
  (factor J*g,slope J g (Bethe.branchRoot J n 0 g),Bethe.branchRoot J n 0 g)

theorem data_limit (hn : 0 < n) (h : 2*n ≤ J) :
    Tendsto (data J n) (𝓝[>] 0) (𝓝 (0,eigen (angle J n),angle J n)) :=
  (to_zero J).prodMk_nhds ((slope_limit hn h).prodMk_nhds
    (Bethe.root_first hn h (left_mem_Icc.mpr zero_le_one)).value)

theorem near_cont (J : ℕ) : Continuous (fun z : Params => near J z.1 z.2.1 z.2.2) := by
  have u : Continuous (fun z : Params => standing J z.2.2) :=
    continuous_pi fun i => by unfold standing; fun_prop
  unfold near weight edgeSize front bulkRate
  fun_prop

theorem wave_cont (J : ℕ) : Continuous (fun z : Params => wave J z.1 z.2.1 z.2.2) := by
  unfold wave nextSize front edgeSize bulkRate
  exact (near_cont J).add (by fun_prop)

theorem residual_cont (J : ℕ) (β δ : ℝ) :
    Continuous (fun z : Params => residual J β δ z.1 z.2.1 z.2.2) := by
  have u := near_cont J
  unfold residual lead narrow wide nextSize foldTrace offset bulkRate edgeSize front
  exact Continuous.add (by fun_prop) (continuous_const.matrix_mulVec (wave_cont J))

def rationalWave (J n : ℕ) (g : ℝ) :=
  wave J (data J n g).1 (data J n g).2.1 (data J n g).2.2

def rationalResidual (J n : ℕ) (β δ g : ℝ) :=
  residual J β δ (data J n g).1 (data J n g).2.1 (data J n g).2.2

theorem on_rational (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J) (β δ : ℝ) {g : ℝ} (hg : 0 < g) :
    EvenLine (rationalWave J n g) ∧
    (model J β δ).total (factor J*g) *ᵥ rationalWave J n g -
      (Bethe.level J n g 0-2) • rationalWave J n g =
        (factor J*g)^4 • rationalResidual J n β δ g := by
  have s : Bethe.Solution J n g 0 (Bethe.branchRoot J n 0 g) :=
    Bethe.root_solves hn h hg.le (left_mem_Icc.mpr zero_le_one)
  refine ⟨wave_even J (data J n g).1 (data J n g).2.1 (data J n g).2.2,?_⟩
  exact exact_residual hJ hg s β δ

theorem rational_limit (hn : 0 < n) (h : 2*n ≤ J) (β δ : ℝ) :
    Tendsto (rationalWave J n) (𝓝[>] 0) (𝓝 (standing J (angle J n))) ∧
    Tendsto (rationalResidual J n β δ) (𝓝[>] 0)
      (𝓝 (residual J β δ 0 (eigen (angle J n)) (angle J n))) := by
  have d := data_limit hn h
  rw [← wave_zero J (eigen (angle J n)) (angle J n)]
  exact ⟨((wave_cont J).tendsto (0,eigen (angle J n),angle J n)).comp d,
    ((residual_cont J β δ).tendsto (0,eigen (angle J n),angle J n)).comp d⟩

theorem particle_shift (hJ : 3 ≤ J) (hn : 0 < n) (h : 2*n ≤ J)
    (hf : Path (Level J β δ) J n f) :
    Tendsto (fun g => (f g-(Bethe.level J n g 0-2))/g^4) (𝓝[>] 0)
      (𝓝 (-β*factor J*penalty J n)) := by
  rw [level_eq hJ] at hf
  obtain ⟨a,z⟩ := rational_limit hn h β δ
  have m := comparison (b := fun g => Bethe.level J n g 0-2)
    (by omega : 2 ≤ J) h hf a z (by
      filter_upwards [self_mem_nhdsWithin] with g hg
      exact on_rational hJ hn h β δ (show 0 < g from hg))
  dsimp only at m
  rw [energy_coefficient hJ hn h β δ] at m
  exact m

end
end Theory.PlaneWave.FourLoop
