import math.RuelleTranslation

/-!
# Spacelike separation of two almost local observables

Translate one of two fixed observables along a spatial ray with arbitrary
fixed offset. Approximation in expanding boxes reduces the operator norm
estimate to exact commutation in spacelike separated regions.
-/
namespace Theory.Ruelle
open Filter Set ContinuousLinearMap
noncomputable section

def box (t : ℝ) : Set Event := {x | |x.1| ≤ t/8 ∧ ‖x.2‖ ≤ t/8}

def axis : Velocity := EuclideanSpace.single 0 (1 : ℝ)

def ray (t : ℝ) : Event := (0, t • axis)

theorem ray_separation (y : Event) :
    ∀ᶠ t in atTop, Spacelike (box t) ((fun x => ray t + y + x) '' box t) := by
  filter_upwards [eventually_gt_atTop (4*(‖y.2‖ + |y.1|))] with t ht
  have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht
  rintro x ⟨hx, hx'⟩ _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  have he : ‖t • axis‖ = t := by
    simp [axis, norm_smul, Real.norm_eq_abs, abs_of_pos ht']
  have h₁ := norm_le_norm_sub_add (t • axis + y.2 + z.2) x.2
  have h₂ := norm_le_norm_sub_add (t • axis + y.2 + z.2 - z.2) (-z.2)
  have h₃ := norm_le_norm_sub_add (t • axis) (-y.2)
  rw [add_sub_cancel_right, sub_neg_eq_add, norm_neg] at h₂
  rw [sub_neg_eq_add, norm_neg, he] at h₃
  rw [dist_comm, dist_eq_norm]
  simp only [ray, Prod.fst_add, Prod.snd_add, zero_add]
  linarith [abs_sub (x.1) (y.1 + z.1), abs_add_le y.1 z.1]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {A B : Op H}

def Almost (N : Net H) (A : Op H) :=
  ∃ L : ℝ → Op H, (∀ t > 0, L t ∈ N.alg (box t)) ∧ Rapid (fun t => A - L t)

theorem Almost.adj (ha : Almost N A) : Almost N (adjoint A) := by
  obtain ⟨L, hl, he⟩ := ha
  exact ⟨fun t => adjoint (L t), fun t ht => N.star_mem (hl t ht), by
    simpa only [Rapid, ← map_sub, adjoint.norm_map] using he⟩

def Covariant (N : Net H) (W : World H) :=
  ∀ a s C, C ∈ N.alg s → W.shift a C ∈ N.alg ((fun x => a + x) '' s)

theorem Almost.commute {W : World H} (ha : Almost N A) (hb : Almost N B)
    (hc : Covariant N W) (y : Event) :
    Separated (fun _ => A) (fun t => W.shift (ray t + y) B) := by
  obtain ⟨L, hl, he⟩ := ha
  obtain ⟨K, hk, hf⟩ := hb
  have hr : Rapid (fun t => W.shift (ray t+y) B - W.shift (ray t+y) (K t)) := by
    intro n
    filter_upwards [hf n] with t ht
    rw [W.shift_sub]
    exact (W.shift_le _ _).trans ht
  have ht : Tame (fun t => W.shift (ray t+y) B) :=
    ⟨1, by
      filter_upwards [eventually_ge_atTop ‖B‖] with t h
      rw [pow_one]
      exact (W.shift_le _ _).trans h⟩
  have hn : Tame L := by simpa using (Tame.const A).sub he.tame
  apply (Rapid.add (he.separated ht) (hr.separated hn).symm).congr
  filter_upwards [ray_separation y, eventually_gt_atTop (0 : ℝ)] with t hs hp
  have heq : L t * W.shift (ray t+y) (K t) = W.shift (ray t+y) (K t) * L t :=
    N.locality hs (hl t hp) (hc _ _ _ (hk t hp))
  simp only [bracket, mul_sub, sub_mul, heq]
  abel

end
end Theory.Ruelle
