import math.BMNBetheUnique
import math.BMNBetheRate
import math.BMNSphereExtraction

/-!
# The unique finite spectra, their weak coefficients and the string response
-/
namespace Theory.PlaneWave.Bethe
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology

variable {J n : ℕ} {g d : ℝ}

theorem every_sequence (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) {x : ℕ → ℝ}
    (h : ∀ᶠ J in atTop, Solution J n g d (x J)) :
    Sequence g d n x := by
  have u := ((angle_zero n).const_mul (2*frequency g n)).const_sub (phaseSize n)
  rw [mul_zero,sub_zero] at u
  refine ⟨h,tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [h] with J s
    linarith [(s.error hg hd).2]
  filter_upwards [h] with J s
  linarith [(s.error hg hd).1,s.pos]

theorem root_sequence (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) (hn : 0 < n) :
    Sequence g d n (fun J => root J n g d) := by
  apply every_sequence hg hd
  filter_upwards [eventually_ge_atTop (2*n)] with J h
  exact root_solves hn h hg hd

theorem level_rate (hg : 0 ≤ g) (hd : d ∈ Icc 0 1) (hn : 0 < n) :
    Tendsto (fun J : ℕ => J*(level J n g d-bulkEnergy g n)) atTop (𝓝 (correction g d n)) :=
  (root_sequence hg hd hn).energy_rate hg

theorem level_weak (hn : 0 < n) (h : 2*n ≤ J) (hd : d ∈ Icc 0 1) :
    Expansion (fun g => level J n g d - 2) (firstCoeff J n) (secondCoeff J n) := by
  obtain ⟨x,k,hx⟩ := weak_solutions d hn h
  have t : (fun g => root J n g d) =ᶠ[𝓝[>] 0] x := by
    filter_upwards [self_mem_nhdsWithin,k] with g hg u
    exact (u.eq_root hn h (show 0 < g from hg).le hd).symm
  refine two_loop_expansion (d := d) hn h ?_ (hx.congr' t.symm)
  filter_upwards [self_mem_nhdsWithin] with g hg
  exact root_solves hn h (show 0 < g from hg).le hd

theorem string_iff (hg : 0 < g) (hd : d ∈ Icc 0 1) (hn : 0 < n) :
    (∃ b, Sphere.Response g n b ∧
      Tendsto (fun J : ℕ => J*(level J n g d-bulkEnergy g n)) atTop (𝓝 b)) ↔ d = 1 := by
  constructor
  · rintro ⟨b,k,t⟩
    exact (matches_iff hg hn d).mp ((tendsto_nhds_unique (level_rate hg.le hd hn) t).trans
      ((Sphere.response_iff hg.le hn b).mp k))
  rintro rfl
  exact ⟨_,(Sphere.response_iff hg.le hn _).mpr ((matches_iff hg hn 1).mpr rfl),
    level_rate hg.le hd hn⟩

theorem gap_rate (hg : 0 < g) (hn : 0 < n) :
    Tendsto (fun J : ℕ => J*(level J n g 0-level J n g 1)) atTop
      (𝓝 (mismatch g n)) := by
  have t := (level_rate hg.le (left_mem_Icc.mpr zero_le_one) hn).sub
    (level_rate hg.le (right_mem_Icc.mpr zero_le_one) hn)
  simpa only [correction,sub_zero,sub_self,mul_sub,one_mul,zero_mul,add_zero,
    sub_sub_sub_cancel_right,add_sub_cancel_left] using t

end
end Theory.PlaneWave.Bethe
