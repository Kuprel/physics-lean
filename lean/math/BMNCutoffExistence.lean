import math.BMNCutoffContinuity

/-!
# Existence of energy levels from a nonzero limiting determinant
-/
namespace Theory.PlaneWave.Cutoff
noncomputable section
set_option autoImplicit false

open Filter Topology
variable {ι : Type*} {F : Filter ι} {M : ι → ℕ} {z p e : ι → ℝ}
variable {g D V : ℝ} {n : ℕ}

structure Scaled (F : Filter ι) (M : ι → ℕ) (z : ι → ℝ) (g : ℝ) (n : ℕ)
    (p : ι → ℝ) (D V : ℝ) : Prop where
  nonzero : ∀ᶠ i in F, p i ≠ 0
  det : ∀ e : ι → ℝ, Tendsto e F (𝓝 (bulkEnergy g n)) →
    Tendsto (fun i => (system (M i) g n (e i) (z i)).det / p i) F (𝓝 D)
  num : ∀ e : ι → ℝ, Tendsto e F (𝓝 (bulkEnergy g n)) →
    Tendsto (fun i => value (M i) g n (e i) (z i) / p i) F (𝓝 V)

theorem Scaled.rate (s : Scaled F M z g n p D V) (d : D ≠ 0) (hg : 0 < g)
    (r : Regime F M z) (he : Tendsto e F (𝓝 (bulkEnergy g n))) (h : LevelAt F M z g e) :
    Tendsto (fun i => response g n (e i) (z i)) F (𝓝 (V/D)) := by
  apply recover_ratio (s.det e he) (s.num e he) _ d
  filter_upwards [equations hg r he h] with i hi
  rw [← mul_div_assoc,hi]

def sample (g : ℝ) (n : ℕ) (a z : ℝ) := bulkEnergy g n + z*a

theorem sample_limit (r : Regime F M z) (g : ℝ) (n : ℕ) (a : ℝ) :
    Tendsto (fun i => sample g n a (z i)) F (𝓝 (bulkEnergy g n)) := by
  simpa only [sample,zero_mul,add_zero] using (r.small.mul_const a).const_add (bulkEnergy g n)

theorem Scaled.trial (s : Scaled F M z g n p D V) (r : Regime F M z) (a : ℝ) :
    Tendsto (fun i => (D/(z i*p i)) * test (M i) g n (sample g n a (z i)) (z i))
      F (𝓝 (D*(a*D-V))) := by
  have b := sample_limit r g n a
  apply (((s.det _ b).const_mul a).sub (s.num _ b) |>.const_mul D).congr'
  filter_upwards [s.nonzero,r.positive] with i hi hz
  simp only [test,System.scalar,value,sample]
  field_simp
  ring

theorem Scaled.exists_level (s : Scaled F M z g n p D V) (d : D ≠ 0) (hg : 0 < g)
    (r : Regime F M z) :
    ∃ e : ι → ℝ, LevelAt F M z g e ∧ Tendsto e F (𝓝 (bulkEnergy g n)) ∧
      Tendsto (fun i => response g n (e i) (z i)) F (𝓝 (V/D)) := by
  have low := s.trial r (V/D-1)
  have high := s.trial r (V/D+1)
  rw [show D*((V/D-1)*D-V) = -D^2 by field_simp; ring] at low
  rw [show D*((V/D+1)*D-V) = D^2 by field_simp; ring] at high
  have le : ∀ᶠ i in F, sample g n (V/D-1) (z i) ≤ sample g n (V/D+1) (z i) := by
    filter_upwards [r.positive] with i hi
    unfold sample
    gcongr
    linarith
  obtain ⟨e,he,h⟩ := bracket hg (sample_limit r _ _ _) (sample_limit r _ _ _) le
    (fun i => D/(z i*p i)) (low.eventually (gt_mem_nhds (neg_neg_of_pos (sq_pos_of_ne_zero d))))
    (high.eventually (lt_mem_nhds (sq_pos_of_ne_zero d)))
  have b : LevelAt F M z g e := by
    filter_upwards [h,(s.det _ he).eventually_ne d,r.grows.eventually (eventually_ge_atTop n),
      he.eventually (regular_near hg n)] with i hi a hn hr
    exact sufficient hg.le hn hr (div_ne_zero_iff.mp a).1 hi
  exact ⟨e,b,he,s.rate d hg r he b⟩

end
end Theory.PlaneWave.Cutoff
