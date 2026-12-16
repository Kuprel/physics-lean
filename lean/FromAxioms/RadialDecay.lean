import FromAxioms.RadialModes

/-!
# What decay actually rules out

Multiply the acceleration by r exp(-M r), with M the largest positive
growth rate. This recovers the coefficient at M. Remove only the sum
at each rate, since individual equal-mass contributions can cancel.
-/
namespace FromAxioms.RadialDecay
open Filter Topology RadialModes
noncomputable section

theorem fast (n : ℕ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r : ℝ => r^n * Real.exp (-m*r)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) m hm

theorem vanishes (n : ℕ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r : ℝ => r^n * shape m r) atTop (𝓝 0) := by
  have h := (fast n hm).add ((fast (n+1) hm).const_mul m)
  rw [mul_zero,zero_add] at h
  exact h.congr fun r => by simp only [shape,pow_succ]; ring

def growing (s : Finset ℝ) (w : ℝ → ℝ) (r : ℝ) :=
  ∑ m ∈ s, w m * shape (-m) r

theorem isolate {s : Finset ℝ} {M : ℝ} (hm : M ∈ s) (top : ∀ m ∈ s, m ≤ M)
    (w : ℝ → ℝ) : Tendsto
      (fun r : ℝ => (r * Real.exp (-M*r)) * (growing s w r / r^2))
      atTop (𝓝 (w M * (-M))) := by
  let term := fun (m r : ℝ) => w m * (r⁻¹-m) * Real.exp (-(M-m)*r)
  let lim := fun m => if m = M then w m * (-m) else 0
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h (m : ℝ) (hmem : m ∈ s) : Tendsto (term m) atTop (𝓝 (lim m)) := by
    have h₀ := (hi.sub_const m).const_mul (w m)
    by_cases he : m = M
    · subst m
      simpa [term,lim] using h₀
    · have h₁ := fast 0 (sub_pos.mpr ((top _ hmem).lt_of_ne he))
      simpa [term,lim,he] using h₀.mul h₁
  have H := tendsto_finsetSum s h
  rw [Finset.sum_eq_single_of_mem M hm (fun i _ he => by simp [lim,he]),
    show lim M = _ from if_pos rfl] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [growing,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show term m r = w m * (r⁻¹-m) * Real.exp (-(M-m)*r) from rfl,
    show -(M-m)*r = -M*r + m*r by ring,Real.exp_add,shape,neg_neg]
  field_simp
  ring

theorem remove (s : Finset ℝ) (w : ℝ → ℝ) {L : ℝ}
    (pos : ∀ m ∈ s, 0 < m)
    (h : Tendsto (fun r : ℝ => growing s w r / r^2) atTop (𝓝 L)) :
    ∀ r, growing s w r = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h₀|ne
    · simp [growing,h₀]
    let M := s.max' ne
    have hm : M ∈ s := s.max'_mem ne
    have hl := isolate hm (fun m hmem => s.le_max' m hmem) w
    have hz := tendsto_nhds_unique hl (by
      simpa only [pow_one,zero_mul] using (fast 1 (pos M hm)).mul h :
      Tendsto _ atTop (𝓝 (0:ℝ)))
    have hw : w M = 0 := (mul_eq_zero.mp hz).resolve_right (neg_ne_zero.mpr (pos M hm).ne')
    have eq : growing s w = growing (s.erase M) w := by
      funext r
      rw [growing,growing,Finset.sum_erase_eq_sub hm,hw,zero_mul,sub_zero]
    rw [eq] at h ⊢
    exact ih _ (Finset.erase_ssubset hm)
      (fun _ hi => pos _ (Finset.mem_of_mem_erase hi)) h

theorem invisible {ι : Type*} [Fintype ι] (m w : ι → ℝ) {L : ℝ}
    (pos : ∀ i, 0 ≤ m i) (zero : ∀ i, m i = 0 → w i = 0)
    (h : Tendsto (fun r : ℝ => (∑ i, w i * shape (-m i) r) / r^2) atTop (𝓝 L)) :
    ∀ r, ∑ i, w i * shape (-m i) r = 0 := by
  let s := Finset.univ.filter fun i => 0 < m i
  let W := fun a => ∑ i ∈ s with m i = a, w i
  have eq (r : ℝ) : ∑ i, w i * shape (-m i) r = growing (s.image m) W r := by
    have H : ∑ i, w i * shape (-m i) r = ∑ i ∈ s, w i * shape (-m i) r := by
      unfold s
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < m i
      · simp [hi]
      · simp [hi,zero i (le_antisymm (le_of_not_gt hi) (pos i))]
    rw [H,← Finset.sum_fiberwise_of_maps_to (g := m) (t := s.image m)
      (fun i (hi : i ∈ s) => Finset.mem_image_of_mem m hi),growing]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold W
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  simp only [eq] at h ⊢
  apply remove _ _ _ h
  rintro _ ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp hi).2

end
end FromAxioms.RadialDecay
