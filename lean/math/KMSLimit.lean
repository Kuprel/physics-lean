import math.ModularStrip

/-! # KMS limits on finite time intervals

Divide the analytic continuation by 1+z. Boundedness controls the tails,
while the two local limits control the rest of both edges. The three-lines
theorem then gives uniform convergence on the entire closed strip.
-/
namespace Theory.KMSLimit
open ModularStrip Complex Filter Topology Set
noncomputable section

def Locally (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ R : ℝ, TendstoUniformlyOn u f atTop (Icc (-R) R)

def D (z : ℂ) := z + 1

theorem lower (z : ℂ) (hz : z ∈ strip) : 1 ≤ ‖D z‖ :=
  le_trans (by simp [D,show 0 ≤ z.re from hz.1] : 1 ≤ (D z).re) (re_le_norm _)

theorem ne (z : ℂ) (hz : z ∈ strip) : D z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (lower z hz))

def damp (F : ℂ → ℂ) (z : ℂ) := F z / D z

theorem regular {F : ℂ → ℂ} (h : Regular F) : Regular (damp F) := by
  obtain ⟨B,hB⟩ := h.bound
  have hd : Differentiable ℂ D := by unfold D; fun_prop
  refine ⟨⟨h.hol.differentiableOn.div hd.differentiableOn (fun z hz => ne z (subset hz)),
    by rw [cl]; exact h.cont.div hd.continuous.continuousOn ne⟩, B, ?_⟩
  intro z hz
  rw [damp,norm_div]
  exact (div_le_self (norm_nonneg _) (lower z hz)).trans (hB z hz)

variable {F : ℕ → ℂ → ℂ} {f g : ℝ → ℂ} {B : ℝ}

theorem edge_estimate (b : ∀ n z, z ∈ strip → ‖F n z‖ ≤ B)
    (p : ℝ → ℂ) (hp : ∀ t, p t ∈ strip) (him : ∀ t, (p t).im = t)
    (h : Locally (fun n t => F n (p t)) f) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t, ‖(damp (F m) - damp (F n)) (p t)‖ ≤ ε := by
  let R := (B+B)/ε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (h R) (ε/2)
    (half_pos he))
  refine ⟨N,fun m hm n hn t => ?_⟩
  rw [Pi.sub_apply,damp,damp,← sub_div,norm_div]
  by_cases ht : t ∈ Icc (-R) R
  · refine (div_le_self (norm_nonneg _) (lower _ (hp t))).trans ?_
    rw [← dist_eq_norm]
    exact (dist_triangle_left _ _ (f t)).trans (by
      linarith [(hN m hm t ht),(hN n hn t ht)])
  have ht' : R ≤ |t| := le_of_not_ge (fun hle => ht (abs_le.mp hle))
  have hR : R ≤ ‖D (p t)‖ :=
    ht'.trans (by simpa [D,him] using abs_im_le_norm (D (p t)))
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (lower _ (hp t))),mul_comm ε]
  exact (norm_sub_le _ _).trans ((add_le_add (b m _ (hp t)) (b n _ (hp t))).trans
    ((div_le_iff₀ he).mp hR))

theorem local_limit (u : ∀ n, Regular (F n)) (b : ∀ n z, z ∈ strip → ‖F n z‖ ≤ B)
    (l : Locally (fun n t => F n (edge t)) f)
    (r : Locally (fun n t => F n (1+edge t)) g) :
    ∃ V, Regular V ∧ (∀ z ∈ strip, ‖V z‖ ≤ B) ∧
      (∀ t, V (edge t) = f t) ∧ (∀ t, V (1+edge t) = g t) := by
  have hc : UniformCauchySeqOn (fun n => damp (F n)) atTop strip := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    obtain ⟨L,hL⟩ := edge_estimate b edge left_mem (by simp [edge]) l _ (half_pos he)
    obtain ⟨R,hR⟩ := edge_estimate b (fun t => 1+edge t) right_mem
      (by simp [edge]) r _ (half_pos he)
    refine ⟨max L R,fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (((regular (u m)).sub (regular (u n))).estimate (half_pos he)
      (hL m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn))
      (hR m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn))
      z hz) (half_lt_self he)
  obtain ⟨W,hW,h⟩ := limit_regular (fun n => regular (u n)) hc
  have ht (z : ℂ) (hz : z ∈ strip) : Tendsto (fun n => F n z) atTop (𝓝 (W z * D z)) := by
    simpa only [damp,div_mul_cancel₀ _ (ne z hz)] using (h.tendsto_at hz).mul_const (D z)
  have bound (z : ℂ) (hz : z ∈ strip) : ‖W z * D z‖ ≤ B :=
    le_of_tendsto ((ht z hz).norm) (Eventually.of_forall fun n => b n z hz)
  have hd : Differentiable ℂ D := by unfold D; fun_prop
  refine ⟨fun z => W z * D z,⟨⟨hW.hol.differentiableOn.mul hd.differentiableOn,
    hW.hol.continuousOn.mul hd.continuous.continuousOn⟩,B,bound⟩,bound,?_,?_⟩
  · intro t
    exact tendsto_nhds_unique (ht _ (left_mem t)) ((l |t|).tendsto_at
      (abs_le.mp (le_refl |t|)))
  · intro t
    exact tendsto_nhds_unique (ht _ (right_mem t)) ((r |t|).tendsto_at
      (abs_le.mp (le_refl |t|)))

end
end Theory.KMSLimit
