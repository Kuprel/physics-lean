import FromAxioms.SpinPoincare
import FromAxioms.ParticleFrames

/-!
# Lifting calibrated frame changes

The signal and rod protocols determine a time-preserving affine Lorentz
map. If the spatial orientation is reversed, first reflect one axis.
The resulting proper motion has exactly two lifts, even when identified
by its readings on events alone. The protocols need not realize every
motion in the group.
-/

namespace FromAxioms.SpinAccess
open SpinFrame SpinPoincare Causality Wigner Matrix
noncomputable section

open ParticleFrames SignalAccess RodCalibration
variable {c : ℝ} {G : Subgroup (Equiv.Perm Event)} {send : Event → Event → Prop}

theorem parity (M : timeKeeping) :
    ∃ R : Frame, (R = 1 ∨ R = Helicity.mirror) ∧
      ∃ P : Helicity.properFrames, toMatrix M = realFrames P * R := by
  have d := Helicity.det_sq_of_isFrame (isFrame_toMatrix M)
  rcases sq_eq_one_iff.mp d with pos|neg
  · exact ⟨1,Or.inl rfl,⟨M,pos⟩,(mul_one _).symm⟩
  let J := mkFrame Helicity.mirror Helicity.mirror_isFrame Helicity.mirror_time
  have h : (toMatrix (M*J)).det = 1 := by
    rw [toMatrix_mul,Matrix.det_mul,neg,show toMatrix J = Helicity.mirror from rfl,
      Helicity.det_mirror,neg_mul_neg,one_mul]
  refine ⟨Helicity.mirror,Or.inr rfl,⟨M*J,h⟩,?_⟩
  change toMatrix M = toMatrix M * Helicity.mirror * Helicity.mirror
  rw [mul_assoc,Helicity.mirror_mul_mirror,mul_one]

theorem readings (h : Signals c G send) (r : Rods G) {g : Equiv.Perm Event} (hg : g ∈ G) :
    ∃ R : Frame, (R = 1 ∨ R = Helicity.mirror) ∧
      ∃ u : Lifted, u ≠ other u ∧ ∀ v : Lifted,
        (∀ p, toCoords (stretch c (g p)) = event v (R *ᵥ toCoords (stretch c p))) ↔
        v = u ∨ v = other u := by
  obtain ⟨M,hM⟩ := poincare_3d (relativity (by simp) h r) hg
  obtain ⟨R,e,P,hP⟩ := parity M
  let b : Ordinary := ⟨toCoords (stretch c (g 0)),P⟩
  have affine (p : Event) :
      toCoords (stretch c (g p)) = event b (R *ᵥ toCoords (stretch c p)) := by
    rw [hM,hP,event,Matrix.mulVec_mulVec]
  obtain ⟨u,ne,f⟩ := two_lifts b
  refine ⟨R,e,u,ne,fun v => (Iff.trans ?_ (f v))⟩
  constructor
  · intro hv
    apply faithful
    intro x
    have sq : R * R = 1 := by
      rcases e with rfl|rfl
      · exact one_mul _
      · exact Helicity.mirror_mul_mirror
    let p := stretch c⁻¹ (ofCoords (R *ᵥ x))
    have eq : R *ᵥ toCoords (stretch c p) = x := by
      rw [show p = _ from rfl,stretch_inv h.speed.ne',toCoords_ofCoords,
        Matrix.mulVec_mulVec,sq,one_mulVec]
    rw [same_event,← eq,← hv,affine]
  · intro hv p
    rw [affine,← same_event v,hv]

/-- The same positive-energy shell is obtained from free worldlines
and from the spinor orbit of the rest momentum. -/
theorem orbit_of_charges {m : ℝ} (hm : 0 < m) (hc : 0 < c) (p : Shell (m*c)) :
    (∃ u : Event, BeforeC c 0 u ∧ coords c (FreeAction.four m c u) = p.momentum) ∧
    ∃ A : Spinor, A • rest (mul_pos hm hc) = p := by
  obtain ⟨g,_,hv,_,e⟩ := ParticleFrames.from_rest hm hc p
  exact ⟨⟨g (0,1) - g 0,hv,e⟩,SpinOrbit.massive (mul_pos hm hc) p⟩

/-- The standard boost has positive orientation. Its spatial minor is
the energy divided by the mass, which is also its time-time entry. -/
theorem det_boost {m : ℝ} (hm : 0 < m) (p : Shell m) :
    (boost m p.momentum).det = 1 := by
  let B := boost m p.momentum
  have h := boost_isFrame hm p.on_shell p.energy_pos
  have e := det_space_block_update B 0
  simp only [Pi.zero_apply,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,sub_zero,
    show B.adjugate = _ from h.adjugate_eq,Matrix.smul_apply,smul_eq_mul,frameInv_zero_zero] at e
  have spatial_det : (Matrix.of fun i k : Fin 3 => B i.succ k.succ).det = B 0 0 := by
    have hp := p.on_shell
    rw [Wigner.interval] at hp
    have pos := add_pos p.energy_pos hm
    simp [Matrix.det_fin_three,B,boost]
    field_simp
    ring_nf
    grind
  apply mul_right_cancel₀ (boost_time hm p.energy_pos).ne'
  exact e.symm.trans (spatial_det.trans (one_mul _).symm)

/-- The Wigner rotation is proper exactly for a proper frame change. -/
theorem orientation {m : ℝ} (hm : 0 < m) (Λ : timeKeeping) (p : Shell m) :
    (wignerRotation hm Λ p : Matrix (Fin 3) (Fin 3) ℝ).det = (toMatrix Λ).det := by
  rw [← det_embed,embed_wignerRotation,det_mul,det_mul,det_nonsing_inv,det_boost hm p,
    ← smul_momentum,det_boost hm (Λ • p),Ring.inverse_one,one_mul,mul_one]
end
end FromAxioms.SpinAccess
