import FromAxioms.SpinProjective
import FromAxioms.TranslationCovariance

/-!
# A global lift on the spin Poincaré group

Assemble the two subgroups using the exact semidirect product law.
The spin transformations are uniquely determined. A translation is a
commutator with a fixed Lorentz transformation, so the translation
operators are also unique.
-/
namespace FromAxioms.ProjectivePoincare

open Matrix SpinFrame SpinPoincare SpinAffine CentralPhases TranslationPhases
open scoped commutatorElement
noncomputable section

def linear {G : Type} [Group G] (L : G →* Frame) : G →* Motion L where
  toFun a := ⟨0,a⟩
  map_one' := rfl
  map_mul' a b := Motion.ext (show (0 : Four) = 0 + L a *ᵥ 0 by simp) rfl

theorem continuous_linear {G : Type} [Group G] [TopologicalSpace G] (L : G →* Frame) :
    Continuous (linear L) := (coordinates L).symm.continuous.comp
      ((continuous_const (y := (0 : Four))).prodMk continuous_id)

def trans (v : Four) : Lifted := ⟨v,1⟩

theorem continuous_trans : Continuous trans :=
  (coordinates spinFrames).symm.continuous.comp (continuous_id.prodMk (continuous_const (y := (1 : Spinor))))

theorem trans_add (v w : Four) : trans (v+w) = trans v * trans w := by
  apply Motion.ext
  · change v+w = v + spinFrames 1 *ᵥ w
    rw [map_one, Matrix.one_mulVec]
  · exact (one_mul (1 : Spinor)).symm

theorem conjugate (a : Spinor) (v : Four) :
    linear spinFrames a * trans v * (linear spinFrames a)⁻¹ = trans (change a v) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Motion.ext
  · change (0 : Four) + matrix a *ᵥ v = change a v + spinFrames 1 *ᵥ 0
    rw [zero_add, Matrix.mulVec_zero, add_zero, change_matrix]
  · exact (mul_one a).trans (one_mul a).symm

theorem decompose (g : Lifted) : trans g.shift * linear spinFrames g.linear = g := by
  apply Motion.ext
  · change g.shift + spinFrames 1 *ᵥ 0 = g.shift
    rw [Matrix.mulVec_zero, add_zero]
  · exact one_mul g.linear

theorem translation_commutator (v : Four) : ⁅linear spinFrames boost, trans (pre v)⁆ = trans v := by
  rw [commutatorElement_def, conjugate, mul_inv_eq_iff_eq_mul, ← trans_add,
    sub_eq_iff_eq_add.mp (pre_right v)]

variable {U Q : Type*} [Group U] [Group Q] [TopologicalSpace U] [TopologicalSpace Q]
  (D : Extension U Q)

theorem rigid {f g : Lifted →* U} (same : ∀ a, D.π (f a) = D.π (g a)) : f = g := by
  have he : f.comp (linear spinFrames) = g.comp (linear spinFrames) :=
    SpinProjective.rigid D _ _ (fun a => same _)
  have hl (a) : f (linear spinFrames a) = g (linear spinFrames a) := DFunLike.congr_fun he a
  have ht (v) : f (trans v) = g (trans v) := by
    rw [← translation_commutator v, map_commutatorElement, map_commutatorElement,
      ← D.comm_project, ← D.comm_project, same, same]
  apply MonoidHom.ext
  intro a
  rw [← decompose a, map_mul, map_mul, ht, hl]

variable [IsTopologicalGroup U] [T2Space U]

set_option maxHeartbeats 600000 in
def build (A : Action D) : Lifted →* U where
  toFun g := A.lift g.shift * A.S g.linear
  map_one' := by
    have h : A.lift 0 = 1 := by
      apply mul_right_cancel (b := A.lift 0)
      rw [← A.add_lift, zero_add, one_mul]
    change A.lift 0 * A.S 1 = 1
    rw [h,map_one,one_mul]
  map_mul' g h := by
    change A.lift (g.shift + matrix g.linear *ᵥ h.shift) * A.S (g.linear * h.linear) = _
    rw [A.add_lift, change_matrix, ← TranslationCovariance.covariance A g.linear h.shift, map_mul]
    group

theorem continuous_build (A : Action D) (h : Continuous A.S) : Continuous (build D A) :=
  (A.continuous_lift.comp (continuous_fst.comp (coordinates spinFrames).continuous)).mul
    (h.comp (continuous_snd.comp (coordinates spinFrames).continuous))

theorem lift (ρ : Ordinary →* Q) (c : Continuous ρ) :
    ∃! f : Lifted →* U, Continuous f ∧ ∀ a, D.π (f a) = ρ (projection a) := by
  let P := ρ.comp projection
  have cp : Continuous P := c.comp covering.continuous
  let L := ρ.comp (linear realFrames)
  obtain ⟨S, ⟨cs,hs⟩, _⟩ := SpinProjective.lorentz D L (c.comp (continuous_linear _))
  have hl (a) : D.π (S a) = P (linear spinFrames a) := hs a
  let A : Action D :=
    { S := S
      T := fun v => P (trans v)
      cont := cp.comp continuous_trans
      add := by intro v w; rw [trans_add, map_mul]
      cov := by
        intro a v
        rw [hl, ← map_inv, ← map_mul, ← map_mul, conjugate] }
  have hp (a : Lifted) : D.π (build D A a) = ρ (projection a) := by
    change D.π (A.lift a.shift * S a.linear) = P a
    rw [map_mul, A.project, hl]
    exact (map_mul P (trans a.shift) (linear spinFrames a.linear)).symm.trans
      (congrArg P (decompose a))
  exact ⟨build D A, ⟨continuous_build D A cs, hp⟩, fun f hf =>
    rigid D fun a => (hf.2 a).trans (hp a).symm⟩

end
end FromAxioms.ProjectivePoincare
