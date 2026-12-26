import math.BTZReconstruction

/-!
# The open AdS region and its exterior chart
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

variable {k l : ℝ}

theorem outside_open (k l : ℝ) : IsOpen (outside k l) :=
  isOpen_lt continuous_const continuous_snd.snd

theorem outer_cont (k l : ℝ) : Continuous (outer k l) := by
  unfold outer angularSq
  fun_prop

theorem beam_cont (k l : ℝ) : Continuous (fun X : SL => beam k l X.val) := by
  unfold beam
  fun_prop

theorem region_open (k l : ℝ) : IsOpen (region k l) :=
  (isOpen_lt continuous_const (outer_cont k l)).inter
    ((isOpen_lt continuous_const (beam_cont k l)).inter
      ((isOpen_lt continuous_const (beam_cont (-k) l)).inter
        (isOpen_lt continuous_const (beam_cont k (-l)))))

theorem image_cont (k l : ℝ) : Continuous (imagePoint k l) := by
  have cb : Continuous base := by
    apply continuous_induced_rng.mpr
    change Continuous (fun r => (base r).val)
    simp_rw [base_eq]
    fun_prop
  exact (((continuous_flow (hill (k^2))).comp
    (continuous_snd.fst.add continuous_fst)).mul (cb.comp continuous_snd.snd)).mul
    ((continuous_flow (hill (l^2))).comp (continuous_snd.fst.sub continuous_fst))

theorem weight_cont (k l : ℝ) {X : SL} (hp : 0 < beam k l X.val)
    {f : SL → ℝ} (hc : Continuous f) (h : 0 < f X+k+l) :
    ContinuousAt (fun Y : SL => weight k l (f Y) Y.val) X :=
  ((beam_cont k l).continuousAt.log hp.ne').sub
    (((hc.add continuous_const).add continuous_const).continuousAt.log h.ne')

theorem inverse_cont (hk : 0 ≤ k) (hl : 0 ≤ l) {X : SL} (h : X ∈ region k l) :
    ContinuousAt (inversePoint k l) X := by
  have hr := h.1
  have c := outer_cont k l
  have w := weight_cont k l h.2.1 c (by linarith)
  have u : ContinuousAt (fun Y : SL => uCoord k l (outer k l Y) Y.val) X := by
    by_cases e : k = 0
    · simp only [uCoord,ite_eq_left e]
      refine ContinuousAt.sub (ContinuousAt.div₀ ?_ (beam_cont k l).continuousAt h.2.1.ne')
        (continuousAt_const.div (c.add continuous_const).continuousAt (by dsimp; linarith))
      fun_prop
    simp only [uCoord,ite_eq_right e]
    exact (w.sub (weight_cont (-k) l h.2.2.1 c (by linarith))).div_const _
  have v : ContinuousAt (fun Y : SL => vCoord k l (outer k l Y) Y.val) X := by
    by_cases e : l = 0
    · simp only [vCoord,ite_eq_left e]
      refine ContinuousAt.sub (ContinuousAt.div₀ ?_ (beam_cont k l).continuousAt h.2.1.ne')
        (continuousAt_const.div (c.add continuous_const).continuousAt (by dsimp; linarith))
      fun_prop
    simp only [vCoord,ite_eq_right e]
    exact (w.sub (weight_cont k (-l) h.2.2.2 c (by linarith))).div_const _
  exact ((u.sub v).div_const 2).prodMk_nhds (((u.add v).div_const 2).prodMk_nhds c.continuousAt)

def exteriorChart (hk : 0 ≤ k) (hl : 0 ≤ l) : outside k l ≃ₜ region k l where
  toFun p := ⟨imagePoint k l p.val,inside hk hl p.2 _ _⟩
  invFun X := ⟨inversePoint k l X.val,X.2.1⟩
  left_inv p := Subtype.ext (inverse_image hk hl p.2)
  right_inv X := Subtype.ext (image_inverse hk hl X.2)
  continuous_toFun := ((image_cont k l).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.mpr
    fun X => (inverse_cont hk hl X.2).comp continuousAt_subtypeVal) _

theorem acts (k l s : ℝ) (p : Coordinates) :
    orbit (hill (k^2)) (hill (l^2)) (imagePoint k l p) s =
      imagePoint k l (p.1+s,p.2) := (equivariant _ _ _ _ _ _).symm

theorem invariant (hk : 0 ≤ k) (hl : 0 ≤ l) {X : SL} (h : X ∈ region k l) (s : ℝ) :
    orbit (hill (k^2)) (hill (l^2)) X s ∈ region k l := by
  rw [← image_exact hk hl] at h ⊢
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨(p.1+s,p.2),hp,(acts k l s p).symm⟩

end
end Theory.BTZQuotient
