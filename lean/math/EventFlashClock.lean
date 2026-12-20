import math.EventOrbitReceiver

/-!
# Two measured periods

All intervals in this file are measured in the proper time of
the orbiting receiver. The reciprocal difference eliminates the
photon sphere. The product has a different cancellation when
combined with the squared sine of the shadow's angular radius.
-/
namespace Theory.EventGeometry.Spherical.Optics
noncomputable section
open Real Set Filter Topology

def Spacing (u : ℕ → ℝ) (t : ℝ) :=
  (∀ i, 0 < u i ∧ u i < t) ∧ StrictMono u ∧ Tendsto u atTop (𝓝 t)

theorem Receiver.spacing {G : Exterior} (R : Receiver G) {c d : ℝ} (p : 0 < c) (h : 0 ≤ d) :
    Spacing (fun n => c*R.gap d n) (c*(2*π/(√(G.A G.p)-R.Ω))) := by
  have z := R.gap_increases h
  have l := R.gap_limit d
  refine ⟨fun n => ⟨?_,?_⟩,fun _ _ w => mul_lt_mul_of_pos_left (z w) p,l.const_mul _⟩
  · change 0 < c*R.gap d n
    rw [R.gap_eq]
    exact mul_pos p (R.interval_pos (lap_nonneg h n))
  · exact mul_lt_mul_of_pos_left ((z (Nat.lt_succ_self n)).trans_le
      (z.monotone.ge_of_tendsto l _)) p

def split (C D : ℝ) := π*(1/D-1/C)
def optical (C D : ℝ) := π*(1/D+1/C)
def orbitSize (C D S : ℝ) := C*D/(4*π^2*S)

namespace Flash
variable {G : Exterior} (F : Flash G)

def longer := F.clock*(2*π/(√(G.A G.p)-F.ω))
def shorter := F.clock*(2*π/(√(G.A G.p)+F.ω))
def shadow := G.Q F.x/(F.x*(G.A G.p-G.A F.x))
def withMotion (d : ℝ) (n : ℕ) := F.clock*F.co.gap d n
def against (d : ℝ) (n : ℕ) := F.clock*F.counter.gap (2*π-d) n

theorem delays {d : ℝ} (h : d ∈ Icc 0 (2*π)) :
    Spacing (F.withMotion d) F.longer ∧ Spacing (F.against d) F.shorter := by
  refine ⟨F.co.spacing F.clock_pos h.1,?_⟩
  simpa only [against,shorter,counter,sub_neg_eq_add] using!
    F.counter.spacing F.clock_pos (sub_nonneg.mpr h.2)

theorem ordered : 0 < F.shorter ∧ F.shorter < F.longer := by
  have p := sqrt_pos.mpr (G.rising _ G.hp.le)
  have v := F.omega_pos
  exact ⟨mul_pos F.clock_pos (by positivity),mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left (by positivity) (sub_pos.mpr F.slower)
      (by linarith only [v])) F.clock_pos⟩

theorem separated : split F.longer F.shorter = √F.orbit.vertical ∧
    optical F.longer F.shorter = √(G.A G.p)/F.clock := by
  have u := F.clock_pos
  have s := sub_pos.mpr F.slower
  have v := F.omega_pos
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  have k : √F.orbit.vertical = F.ω/F.clock := by
    rw [orbit,Site.vertical,G.site_q,sqrt_div (G.site F.x F.above).ha.le]
    rfl
  rw [k,split,optical,longer,shorter]
  constructor <;> field_simp <;> ring

theorem silhouette : Cap (G.Pass F.x F.orbit.rider) F.shadow := G.moving F.above

theorem radius : orbitSize F.longer F.shorter F.shadow = F.x := by
  have c := F.clock_pos
  have p := G.p_pos.trans F.above
  have s := sub_pos.mpr F.slower
  have v := F.omega_pos
  have b := sqrt_pos.mpr (G.rising _ G.hp.le)
  have u : G.A G.p-G.A F.x = (√(G.A G.p)-F.ω)*(√(G.A G.p)+F.ω) := by
    rw [mul_comm (_-_ : ℝ) (_+_),← sq_sub_sq,ω,sq_sqrt (G.rising _ G.hp.le).le,
      sq_sqrt (G.rising _ (G.hp.trans F.above).le).le]
  have z : F.clock^2 = G.Q F.x := sq_sqrt (G.intercept_pos F.above).le
  rw [orbitSize,longer,shorter,shadow,u,← z]
  field_simp
  norm_num

end Flash
end
end Theory.EventGeometry.Spherical.Optics
