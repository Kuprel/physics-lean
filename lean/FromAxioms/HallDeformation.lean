import FromAxioms.HallStability

/-!
# Continuous deformations of periodic bands

For two sufficiently close slices of a continuous family, interpolate
the intertwiner with the identity. Conjugation gives a smooth path of
idempotents even when the original parameter dependence is only
continuous. Saturating each coordinate separately preserves both seams.
-/
namespace FromAxioms.Hall
noncomputable section
open Set Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ContDiff Real
open Adiabatic
variable {n : ℕ}

def window : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
def clamp (t : ℝ) := window t * t
def box (p : Point) : Point := (clamp p.1,clamp p.2)

theorem box_reg : ContDiff ℝ 2 box := by
  have hc : ContDiff ℝ 2 clamp := window.contDiff.mul contDiff_id
  exact (hc.comp contDiff_fst).prodMk (hc.comp contDiff_snd)

theorem clamp_local {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp =ᶠ[𝓝 t] id := by
  have hn : ‖t‖ < 2 := by rw [Real.norm_of_nonneg ht.1]; linarith [ht.2]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
  rw [clamp,window.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hy.le),
    one_mul,id_eq]

theorem box_bound (p : Point) : box p ∈ Metric.closedBall (0:Point) 3 := by
  have h (t : ℝ) : ‖clamp t‖ ≤ 3 := by
    rcases le_total 3 ‖t‖ with ht|ht
    · have hz : window t = 0 := window.zero_of_le_dist (by rwa [dist_zero_right])
      simp [clamp,hz]
    · rw [clamp,norm_mul,Real.norm_of_nonneg window.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) window.le_one).trans ht
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (h _) (h _)

theorem box_chern (P : Point → M n) : chern (P ∘ box) = chern P := by
  have he : cellIntegral (curvature (P ∘ box)) = cellIntegral (curvature P) := by
    apply cell_congr
    intro p hp
    have hh : P ∘ box =ᶠ[𝓝 p] P := by
      filter_upwards [continuous_fst.continuousAt.eventually (clamp_local hp.1),
        continuous_snd.continuousAt.eventually (clamp_local hp.2)] with q h₁ h₂
      exact congrArg P (Prod.ext h₁ h₂)
    simp only [curvature,d,hh.fderiv_eq,hh.self_of_nhds]
  rw [chern,he,chern]

theorem box_lattice {P : Point → M n} (h : Lattice P) : Lattice (P ∘ box) := by
  have hz : clamp 0 = 0 := (clamp_local (left_mem_Icc.mpr zero_le_one)).self_of_nhds
  have ho : clamp 1 = 1 := (clamp_local (right_mem_Icc.mpr zero_le_one)).self_of_nhds
  constructor <;> intro t <;> simp only [Function.comp_apply,box,hz,ho,h.1,h.2]

def blend (u : ℝ) (A B : M n) : M n := 1 + u • (bridge A B - 1)

theorem near {P : ℝ → Point → M n} (hc : Continuous (Function.uncurry P))
    (hi : ∀ s p, P s p * P s p = P s p) (s : ℝ) :
    ∀ᶠ r in 𝓝 s, ∀ t : ℝ, ∀ p : Point, IsUnit
      (blend (Real.smoothTransition t) (P r (box p)) (P s (box p))) := by
  let F := fun z : ℝ × ℝ × Point => blend z.2.1 (P z.1 z.2.2) (P s z.2.2)
  have hf : Continuous F := by
    have h₁ : Continuous (fun z : ℝ × ℝ × Point => P z.1 z.2.2) :=
      hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have h₂ : Continuous (fun z : ℝ × ℝ × Point => P s z.2.2) :=
      hc.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))
    unfold F blend bridge
    fun_prop
  let K := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Point) 3
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have ho : IsOpen {z | IsUnit (F z)} := Units.isOpen.preimage hf
  have hh : ({s}:Set ℝ) ×ˢ K ⊆ {z | IsUnit (F z)} := by
    rintro ⟨r,t,p⟩ ⟨(hr : r = s),_⟩
    simp [F,hr,blend,bridge_self (hi _ _)]
  obtain ⟨u,v,hu,_,hs,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hk ho hh
  filter_upwards [hu.mem_nhds (hs (mem_singleton s))] with r hr t p
  exact hsub (show (r,Real.smoothTransition t,box p) ∈ u ×ˢ v from
    ⟨hr,hv ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,box_bound p⟩⟩)


def conjugated (U P : M n) := U * P * Ring.inverse U

theorem conjugated_sq {U P : M n} (hu : IsUnit U) (hp : P*P = P) :
    conjugated U P * conjugated U P = conjugated U P := by
  rw [conjugated,← mul_assoc,← mul_assoc,Matrix.mul_assoc _ (Ring.inverse U) U,
    Ring.inverse_mul_cancel _ hu,mul_one,Matrix.mul_assoc U P P,hp]

theorem local_path {P Q : Point → M n} (hp : ContDiff ℝ 2 P) (hq : ContDiff ℝ 2 Q)
    (hi : ∀ p, P p * P p = P p) (hj : ∀ p, Q p * Q p = Q p)
    (lp : Lattice P) (lq : Lattice Q)
    (hu : ∀ t p, IsUnit (blend (Real.smoothTransition t) (Q p) (P p))) : chern P = chern Q := by
  let U := fun z : ℝ × Point => blend (Real.smoothTransition z.1) (Q z.2) (P z.2)
  let B := fun z : ℝ × Point => conjugated (U z) (P z.2)
  have hU (z) : IsUnit (U z) := hu _ _
  have hc : ContDiff ℝ 2 U := by
    have ht : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    unfold U blend bridge
    fun_prop
  have hv : ContDiff ℝ 2 (fun z => Ring.inverse (U z)) := by
    change ContDiff ℝ 2 (Ring.inverse ∘ U)
    rw [contDiff_iff_contDiffAt]
    exact fun z => (contDiffAt_ringInverse ℝ (hU z).unit).comp z hc.contDiffAt
  have hb : ContDiff ℝ 2 B := (hc.mul (hp.comp contDiff_snd)).mul hv
  have hl (s) : Lattice (slice B s) := by
    constructor <;> intro t <;> simp only [slice,B,U,lp.1,lp.2,lq.1,lq.2]
  have e0 : slice B 0 = P := by
    funext p
    simp [slice,B,conjugated,U,blend]
  have e1 : slice B 1 = Q := by
    funext p
    have h1 : U (1,p) = bridge (Q p) (P p) := by simp [U,blend]
    have he : U (1,p) * P p = Q p * U (1,p) := by
      rw [h1,bridge_comm (hj _) (hi _)]
    rw [slice]
    change U (1,p) * P p * Ring.inverse (U (1,p)) = _
    rw [he,Matrix.mul_assoc,Ring.mul_inverse_cancel _ (hU _),mul_one]
  have he := homotopy hb (fun s p => conjugated_sq (hU (s,p)) (hi p)) hl 0 1
  rwa [e0,e1] at he

theorem continuous_deformation {P : ℝ → Point → M n} (hc : Continuous (Function.uncurry P))
    (h : ∀ s, ContDiff ℝ 2 (P s)) (hi : ∀ s p, P s p * P s p = P s p)
    (hl : ∀ s, Lattice (P s)) (s t : ℝ) : chern (P s) = chern (P t) := by
  have he : IsLocallyConstant (fun r => chern (P r)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [near hc hi a] with b hb
    have hz := local_path ((h a).comp box_reg) ((h b).comp box_reg)
      (fun x => hi a (box x)) (fun x => hi b (box x)) (box_lattice (hl a))
      (box_lattice (hl b)) hb
    rw [box_chern,box_chern] at hz
    exact hz.symm
  exact he.apply_eq_of_preconnectedSpace s t

/-- The occupied cluster stays separated from the unoccupied states.
Only continuity in the perturbation parameter is needed. -/
theorem hall_plateau {H P : ℝ → Point → M n} (h : ∀ r, Insulator (H r) (P r))
    (hc : Continuous (Function.uncurry P)) :
    ∃ z : ℤ, ∀ r, conductance (H r) (P r) = z ∧ chern (P r) = z := by
  obtain ⟨z,_,hz⟩ := (h 0).integer
  refine ⟨z,fun r => ?_⟩
  have he := continuous_deformation hc (fun a => (h a).proj_reg)
    (fun a p => ((h a).isolated p).idem) (fun a => (h a).seams) r 0
  exact ⟨(h r).tknn.trans (he.trans hz),he.trans hz⟩


end
end FromAxioms.Hall
