import FromAxioms.Adiabatic

/-!
# Adiabatic phase transport in a two-level system

The bands have energies +1 and −1. Start with a parallel unit
eigenvector v in the upper band, viewed as a one-column operator.
Its derivative lies entirely in the lower band. Integrating a
corrected moving frame yields a norm estimate on the state itself.
-/

namespace FromAxioms.Adiabatic
noncomputable section
open Filter Topology Set
variable {A : Type*} [CStarAlgebra A] [Nontrivial A]
  {H P X : ℝ → A}

def phase (r t : ℝ) := Complex.exp (t • freq r)

theorem phase_mul (r s t : ℝ) : phase (r+s) t = phase r t * phase s t := by
  simp [phase,freq,mul_add,Complex.exp_add]

theorem phase_zero (r : ℝ) : phase r 0 = 1 := by simp [phase]
theorem zero_phase (t : ℝ) : phase 0 t = 1 := by simp [phase,freq]

theorem phase_norm (r t : ℝ) : ‖phase r t‖ = 1 := by
  rw [phase,show t • freq r = ((t*r:ℝ):ℂ) * Complex.I by
    simp [freq,Complex.real_smul];ring,Complex.norm_exp_ofReal_mul_I]

theorem phase_rate (r t : ℝ) : HasDerivAt (phase r) (phase r t * freq r) t :=
  ((hasDerivAt_id' t).smul_const (freq r)).cexp.congr_deriv (by simp [phase])

def frame (H X : ℝ → A) (R t : ℝ) := phase (-R) t • (star (evolution H R t) * X t)

theorem frame_rate (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) {R t : ℝ} {x : A}
    (dx : HasDerivAt X x t) :
    HasDerivAt (frame H X R)
      (phase (-R) t • (star (evolution H R t) * x) +
        freq R • (phase (-R) t • (star (evolution H R t) * (H t * X t - X t)))) t := by
  have du : HasDerivAt (evolution H R) ((-freq R • H t) * evolution H R t) t :=
    Dyson.rate _ (continuous_const.smul hc) _
  apply ((phase_rate (-R) t).smul (du.star.mul dx)).congr_deriv
  rw [star_mul,skew hh,show freq (-R) = -freq R by simp [freq]]
  simp only [Pi.mul_apply,mul_sub,neg_smul,neg_neg,smul_mul_assoc,mul_smul_comm,mul_assoc]
  module

theorem frame_norm (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) (R t : ℝ) :
    ‖frame H X R t‖ ≤ ‖X t‖ := by
  rw [frame,norm_smul,phase_norm,one_mul]
  apply (norm_mul_le _ _).trans
  rw [norm_star,CStarRing.norm_of_mem_unitary (unitary_evolution hc hh R t),one_mul]


variable {Y Z : ℝ → A}

def corrected (H X Y : ℝ → A) (R t : ℝ) :=
  frame H Y R t + (2 * freq R) • frame H X R t

theorem corrected_rate (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hx : ∀ t, H t * X t = X t) (hy : ∀ t, H t * Y t = -Y t)
    (dx : ∀ t, HasDerivAt X (Y t) t) (dy : ∀ t, HasDerivAt Y (Z t) t) (R t : ℝ) :
    HasDerivAt (corrected H X Y R) (frame H Z R t) t := by
  have he := frame_rate hc hh (R := R) (dx t)
  have hf := frame_rate hc hh (R := R) (dy t)
  rw [hx,sub_self,mul_zero,smul_zero,smul_zero,add_zero] at he
  rw [hy] at hf
  apply (hf.add (he.const_smul (2 * freq R))).congr_deriv
  simp only [frame,mul_sub,mul_neg]
  module

theorem phase_error (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t)) (R t : ℝ) :
    ‖phase R t • (evolution H R t * X 0) - X t‖ ≤ ‖frame H X R t - frame H X R 0‖ := by
  have hu := unitary_evolution hc hh R t
  have he : phase R t • (evolution H R t * X 0) - X t =
      phase R t • (evolution H R t * (frame H X R 0 - frame H X R t)) := by
    rw [frame,evolve_zero hc,star_one,one_mul,phase_zero,one_smul,frame,mul_sub,smul_sub,
      mul_smul_comm,smul_smul,← phase_mul,add_neg_cancel,zero_phase,one_smul,← mul_assoc,
      (Unitary.mem_iff.mp hu).2,one_mul]
  rw [he,norm_smul,phase_norm,one_mul,norm_sub_rev (frame H X R t)]
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary hu,one_mul]


theorem parallel_limit (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hx : ∀ t, H t * X t = X t) (hy : ∀ t, H t * Y t = -Y t)
    (dx : ∀ t, HasDerivAt X (Y t) t) (dy : ∀ t, HasDerivAt Y (Z t) t)
    (hz : Continuous Z) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun R => phase R t • (evolution H R t * X 0)) atTop (𝓝 (X t)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hz.continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let B := C * ‖t - 0‖ + (‖Y t‖ + ‖Y 0‖)
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (g := fun R : ℝ => (B/2)/R) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with R hr
  apply (phase_error hc hh R t).trans
  have hd := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := C) (f' := frame H Z R)
    (fun u _ => (corrected_rate hc hh hx hy dx dy R u).hasDerivWithinAt)
    (fun u hu => (frame_norm hc hh R u).trans (hC u hu))
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  have he := (norm_sub_le (frame H Y R t) (frame H Y R 0)).trans
    (add_le_add (frame_norm hc hh R t) (frame_norm hc hh R 0))
  have hw : (2*freq R) • (frame H X R t - frame H X R 0) =
      corrected H X Y R t - corrected H X Y R 0 - (frame H Y R t - frame H Y R 0) := by
    rw [smul_sub,corrected,corrected]
    abel
  have hm : ‖(2*freq R) • (frame H X R t - frame H X R 0)‖ ≤ B :=
    hw ▸ (norm_sub_le _ _).trans (add_le_add hd he)
  rw [norm_smul,freq,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg hr.le,one_mul,Complex.norm_ofNat] at hm
  rw [le_div_iff₀ hr,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (by ring : _ = 2 * R * ‖frame H X R t - frame H X R 0‖).trans_le hm


end
end FromAxioms.Adiabatic
