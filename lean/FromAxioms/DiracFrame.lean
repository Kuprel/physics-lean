import FromAxioms.DiracClifford

/-!
# Lifting a time-oriented Lorentz transformation to four-spinors

Match the time axis first, then the three spatial axes. Each step is
either trivial or a spacelike reflection fixing the already matched axes.
Thus covariance of the current is a consequence of the matrix model.
-/
namespace FromAxioms.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open SchwartzMap FourierTransform LineDeriv
open scoped LineDeriv

theorem mink_comm (x y : Event) : mink x y = mink y x := by
  simp only [mink,real_inner_comm x.2,mul_comm x.1]

theorem mink_sub (x y z : Event) : mink (x-y) z = mink x z - mink y z := by
  simp only [mink,Prod.fst_sub,Prod.snd_sub,inner_sub_left]
  ring

theorem mink_scale (a : ℝ) (x y : Event) : mink (a • x) y = a * mink x y := by
  simp only [mink,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
  ring

theorem mink_sub' (x y z : Event) : mink x (y-z) = mink x y - mink x z := by
  rw [mink_comm,mink_sub,mink_comm y,mink_comm z]

theorem mink_scale' (a : ℝ) (x y : Event) : mink x (a • y) = a * mink x y := by
  rw [mink_comm,mink_scale,mink_comm y]

def Preserves (L : Event → Event) := ∀ x y, mink (L x) (L y) = mink x y

def Liftable (L : Event → Event) := ∃ U : Op, ∀ v, current (U v) = L (current v)

theorem mirror_preserves {n : Event} (hn : mink n n = 1) : Preserves (mirror n) := by
  intro x y
  simp only [mirror,mink_sub,mink_scale,mink_sub',mink_scale',hn,mink_comm x n]
  ring

theorem mirror_involutive {n : Event} (hn : mink n n = 1) (x : Event) :
    mirror n (mirror n x) = x := by
  rw [mirror,mirror,mink_sub',mink_scale',hn]
  module

theorem normalize_mirror {d : Event} (hd : 0 < mink d d) :
    ∃ a : ℝ, mink (a • d) (a • d) = 1 := by
  refine ⟨(Real.sqrt (mink d d))⁻¹,?_⟩
  rw [mink_scale,mink_scale',← mul_assoc,← mul_inv,← sq,Real.sq_sqrt hd.le,
    inv_mul_cancel₀ hd.ne']

theorem align {L : Event → Event} (hl : Preserves L) (p : Event)
    (hp : L p ≠ p → 0 < mink (L p - p) (L p - p)) :
    ∃ F : Event → Event, Preserves F ∧ F p = p ∧
      (∀ q, L q = q → F q = q) ∧ (Liftable F → Liftable L) := by
  by_cases he : L p = p
  · exact ⟨L,hl,he,fun _ => id,id⟩
  let d := L p - p
  obtain ⟨a,ha⟩ := normalize_mirror (hp he)
  let n := a • d
  have hn : mink n n = 1 := ha
  refine ⟨mirror n ∘ L,fun x y => (mirror_preserves hn _ _).trans (hl x y),?_,?_,?_⟩
  · have hd : mink d d = 2 * mink d (L p) := by
      simp only [d,mink_sub,mink_sub',hl p p,mink_comm p (L p)]
      ring
    have h1 : a * (a * mink d d) = 1 := by rwa [← mink_scale',← mink_scale]
    simp only [Function.comp_apply,mirror,n,mink_scale,smul_smul]
    rw [show 2 * (a * mink d (L p)) * a = 1 by rw [hd] at h1; linarith,
      one_smul,show d = L p - p from rfl,sub_sub_cancel]
  · intro q hq
    have hz : mink n (L q) = 0 := by
      unfold n d
      rw [mink_scale,mink_sub,hl p q,hq,sub_self,mul_zero]
    rw [Function.comp_apply,mirror,hz,mul_zero,zero_smul,sub_zero,hq]
  · rintro ⟨U,hU⟩
    refine ⟨spinMirror n * U,fun v => ?_⟩
    rw [_root_.mul_apply_eq_comp,mirror_action n hn,hU,Function.comp_apply,mirror_involutive hn]


def timeAxis : Event := (1,0)
def spaceAxis (i : Fin 3) : Event := (0,basis i)

theorem time_coord (p : Event) : mink p timeAxis = -p.1 := by simp [timeAxis,mink]
theorem space_coord (p : Event) (i : Fin 3) : mink p (spaceAxis i) = p.2 i := by
  simp [spaceAxis,mink,basis,EuclideanSpace.inner_single_right]

theorem align_time {L : Event → Event} (hl : Preserves L) (hf : 0 < (L timeAxis).1)
    (hn : L timeAxis ≠ timeAxis) :
    0 < mink (L timeAxis - timeAxis) (L timeAxis - timeAxis) := by
  have he := hl timeAxis timeAxis
  have he' : ‖(L timeAxis).2‖^2 - (L timeAxis).1 * (L timeAxis).1 = -1 := by
    rw [time_coord] at he
    simpa only [mink,real_inner_self_eq_norm_sq] using! he
  have ht : 1 < (L timeAxis).1 := by
    have hp : 1 ≤ (L timeAxis).1 := by nlinarith [sq_nonneg ‖(L timeAxis).2‖]
    refine hp.lt_of_ne ?_
    intro ha
    apply hn
    refine Prod.ext ha.symm (norm_eq_zero.mp ?_)
    nlinarith [sq_nonneg ‖(L timeAxis).2‖]
  rw [mink_sub,mink_sub',mink_sub',hl timeAxis timeAxis,
    mink_comm timeAxis (L timeAxis),time_coord,time_coord]
  change 0 < -1 - -(L timeAxis).1 - (-(L timeAxis).1 - -1)
  linarith

theorem align_space {L : Event → Event} (hl : Preserves L) (ht : L timeAxis = timeAxis)
    (p : Event) (hn : L p ≠ p) : 0 < mink (L p - p) (L p - p) := by
  have he := hl p timeAxis
  rw [ht,time_coord,time_coord,neg_inj] at he
  have hne : (L p).2 ≠ p.2 := fun hh => hn (Prod.ext he hh)
  simp only [mink,Prod.fst_sub,Prod.snd_sub,he,sub_self,mul_zero,sub_zero,
    real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2

theorem fixed_lift {L : Event → Event} (hl : Preserves L) (ht : L timeAxis = timeAxis)
    (hs : ∀ i, L (spaceAxis i) = spaceAxis i) : Liftable L := by
  refine ⟨1,fun v => ?_⟩
  rw [_root_.one_apply_eq_self]
  apply Prod.ext
  · have he := hl (current v) timeAxis
    rw [ht,time_coord,time_coord,neg_inj] at he
    exact he.symm
  · ext i
    have he := hl (current v) (spaceAxis i)
    rw [hs,space_coord,space_coord] at he
    exact he.symm

/-- The spinor action is a complex-linear map independent of the event and the spinor. -/
theorem frame_lift {L : Event → Event} (hl : Preserves L) (hf : 0 < (L timeAxis).1) :
    ∃ U : Op, ∀ v, current (U v) = L (current v) := by
  obtain ⟨A,ha,atime,_,la⟩ := align hl timeAxis (align_time hl hf)
  obtain ⟨B,hb,b0,ba,lb⟩ := align ha (spaceAxis 0) (align_space ha atime _)
  have bt := ba _ atime
  obtain ⟨C,hc,c1,cb,lc⟩ := align hb (spaceAxis 1) (align_space hb bt _)
  have ct := cb _ bt
  obtain ⟨D,hd,d2,dc,ld⟩ := align hc (spaceAxis 2) (align_space hc ct _)
  apply la
  apply lb
  apply lc
  apply ld
  apply fixed_lift hd (dc _ ct)
  intro i
  fin_cases i
  · exact dc _ (cb _ b0)
  · exact dc _ c1
  · exact d2


theorem frame_equiv (L : Event ≃ₗ[ℝ] Event) (hl : Preserves L) (hf : 0 < (L timeAxis).1) :
    ∃ U : S ≃ₗ[ℂ] S, ∀ v, current (U v) = L (current v) := by
  obtain ⟨A,hA⟩ := frame_lift hl hf
  have hin : Function.Injective A := by
    intro v w hv
    have hz : A (v-w) = 0 := by rw [map_sub,hv,sub_self]
    have he : current (v-w) = current 0 := by
      apply L.injective
      rw [← hA,← hA,hz,map_zero]
    have ht := congrArg Prod.fst he
    change ‖v-w‖^2 = ‖(0:S)‖^2 at ht
    simpa [sub_eq_zero] using ht
  exact ⟨LinearEquiv.ofInjectiveEndo A.toLinearMap hin,hA⟩


end
end FromAxioms.DiracHamiltonian
