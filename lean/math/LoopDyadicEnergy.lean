import math.LoopDyadicTime

/-!
# The energy from rational dyadic values

Time convexity gives the energy at a fixed radius. Spatial convexity
provides the bound at every intermediate radius. It is enough to
control the dyadic ratios separately at each positive rational
radius.
-/
namespace Theory.LoopBounds.Dyadic
noncomputable section
set_option autoImplicit false

open Set Filter Topology

def Test (G : ℝ → ℝ → ℝ) :=
  ∀ r : ℚ, 0 < (r:ℝ) → ∃ C : ℝ, ∀ᶠ n in atTop, ratioLog (G r) n ≤ C

def energy (G : ℝ → ℝ → ℝ) (x : ℝ) := -high (G x)

variable {G : ℝ → ℝ → ℝ}

theorem Test.rational (d : Test G) (h : ConvexRows G) (r : ℚ) (k : 0 < (r:ℝ)) :
    Tendsto (fun t => G r t/t) atTop (𝓝 (high (G r))) := by
  obtain ⟨_,z,b⟩ := bounded_of_eventually (d r k)
  exact limit (h.time _ k) (b.finite z)

theorem Test.finite (d : Test G) (h : ConvexRows G) {x : ℝ} (p : 0 < x) :
    BddAbove (range (rate (G x))) := by
  obtain ⟨r,u,v⟩ := exists_rat_btwn p
  obtain ⟨s,w,_⟩ := exists_rat_btwn (show x < x+1 by linarith)
  have k := p.trans w
  have a := (d.rational h r u).max (d.rational h s k)
  refine ⟨max (high (G r)) (high (G s)),?_⟩
  rintro _ ⟨n,rfl⟩
  let y := 2*time n
  apply le_of_tendsto_of_tendsto (line (rate (G x) n) (G x y-rate (G x) n*y)) a
  filter_upwards [eventually_gt_atTop y] with t z
  have e : 0 < t := lt_trans (mul_pos (by norm_num) (time_pos n)) z
  have b := after (h.time _ p) (x:=y) (n:=n) le_rfl z
  have f := (h.per_time e).le_max_of_mem_Icc u k ⟨v.le,w.le⟩
  exact (div_le_div_of_nonneg_right (show rate (G x) n*t+(G x y-rate (G x) n*y) ≤ G x t
    by linarith only [b]) e.le).trans f

theorem Test.potential (d : Test G) (h : ConvexRows G) : Potential G (energy G) := by
  intro x p
  rw [energy,neg_neg]
  exact limit (h.time _ p) (d.finite h p)

theorem Test.defects (d : Test G) (h : ConvexRows G) (R : ℕ) (p : 0 < R) :
    BoundedTime G R := by
  have a : ∃ C : ℝ, ∀ᶠ n in atTop, ratioLog (G R) n ≤ C := by
    simpa only [Rat.cast_natCast] using d R (by positivity)
  obtain ⟨_,z,b⟩ := bounded_of_eventually a
  exact b.time_test z (h.time _ (by positivity))

end
end Theory.LoopBounds.Dyadic
