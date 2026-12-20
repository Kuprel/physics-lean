import math.EventJoint
import math.EventSignature

/-!
# Local coordinates from arbitrarily nearby events

For any jointly smooth, balanced table with a nondegenerate recovered
metric, the first derivatives of comparisons against nearby events span
the cotangent space. Hence a finite-dimensional regular model necessarily
passes the finite local test in every neighborhood. No wave equation or
assumed metric formula enters this implication.
-/

namespace Theory.EventGeometry
noncomputable section
open Filter Topology Set Module
open scoped ContDiff

variable {E : Type*} {D : Table E} {p : E} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

namespace Patch
variable (C : Patch D p V)

theorem invisible (b : Balanced D) (a : Joint D p) {v : V}
    (miss : ∀ᶠ w in near D p, C.differential w v = 0) (u : V) : C.second u v = 0 := by
  have s := C.joint_iff.mp a
  let y := fun w : V => (C.read p,w)
  have t : Tendsto y (𝓝 (C.read p)) (𝓝 C.origin) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have z : (fun w => fderiv ℝ C.kernel (y w) (v,0)) =ᶠ[𝓝 (C.read p)] fun _ => 0 := by
    filter_upwards [t.eventually (s.eventually (by simp)),C.tendsto.eventually miss]
      with w d h
    have e : C.differential (C.write w) =
        (fderiv ℝ C.kernel (y w)).comp (ContinuousLinearMap.inl ℝ V V) :=
      ((d.differentiableAt (by norm_num)).hasFDerivAt.comp (f := fun x => (x,w))
        (C.read p) (hasFDerivAt_prodMk_left _ _)).fderiv
    rw [e] at h
    exact h
  have j := ((s.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have k := ((j.comp (f := y) (C.read p) (hasFDerivAt_prodMk_right _ _)).clm_apply
    (hasFDerivAt_const (v,(0:V)) (C.read p))).fderiv
  simp only [Function.comp_apply] at k
  rw [z.fderiv_eq,fderiv_const_apply] at k
  have zz : Hessian C.kernel C.origin (0,u) (v,0) = 0 := by
    simpa only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.inr_apply] using!
        DFunLike.congr_fun k.symm u
  rw [C.mixed b a,zz,neg_zero]

theorem detected_near (b : Balanced D) (a : Joint D p) (g : Metric D p)
    (v : V) (miss : ∀ᶠ w in near D p, C.differential w v = 0) : v = 0 := by
  obtain ⟨r,_,⟨_,nd,eval⟩,_⟩ := g
  apply C.tangentEquiv.injective
  rw [map_zero]
  apply nd.2
  intro u
  obtain ⟨w,rfl⟩ := C.tangentEquiv.surjective u
  rw [eval,C.pair_eq b a,C.invisible b a miss,zero_div]

include C in
theorem nearby [FiniteDimensional ℝ V] (b : Balanced D) (a : Joint D p) (g : Metric D p)
    {S : Set E} (s : S ∈ near D p) :
    ∃ f : Fin (finrank ℝ V) → E, (∀ i, f i ∈ S) ∧ LocalTest D p (EventGeometry.read D f) := by
  obtain ⟨r,L,e⟩ := dual_basis (fun w : S => (C.differential w.val).toLinearMap)
    (fun v hv => C.detected_near b a g v (by filter_upwards [s] with w hw using hv ⟨w,hw⟩))
  let f := fun i => (r i).val
  refine ⟨f,fun i => (r i).property,C.rechart (f := EventGeometry.read D f)
    (read_smooth D f p) L ?_⟩
  have eq : (L : V →L[ℝ] Readings _) =
      ContinuousLinearMap.pi (fun i => C.differential (f i)) := by
    ext v i
    exact e v i
  rw [eq]
  exact hasFDerivAt_pi.mpr (fun i => ((C.plot (f i)).differentiableAt (by simp)).hasFDerivAt)

end Patch

theorem nearby_iff (b : Balanced D) (a : Joint D p) (g : Metric D p) :
    Nonempty (Patch D p (Readings n)) ↔
    ∀ S ∈ near D p, ∃ f : Fin n → E, (∀ i, f i ∈ S) ∧ LocalTest D p (read D f) := by
  constructor
  · rintro ⟨C⟩ S h
    have u := C.nearby b a g h
    rw [show finrank ℝ (Readings n) = n from (finrank_pi ℝ).trans (Fintype.card_fin n)] at u
    exact u
  · intro t
    obtain ⟨f,_,k⟩ := t univ univ_mem
    exact (show Local D p n from ⟨f,k⟩).patch

namespace Wave.Marks.Passes
variable {M : Wave.Marks E n} (h : M.Passes D)

include h
theorem joint (p : E) : Joint D p := by
  intro X _ _ c d x hc hd sc sd
  have a := M.smooth D p c x hc sc
  have b := M.smooth D p d x hd sd
  have l := M.smooth_height D p c x hc sc
  have r := M.smooth_height D p d x hd sd
  simp_rw [h.reproduces]
  exact ((form_smooth n).contDiffAt.comp x (((l.add r).div_const 2).prodMk (a.sub b))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))

theorem balanced_table : Balanced D := by
  constructor
  · intro p q
    rw [h.reproduces,h.reproduces q p,add_comm (M.height D q),← neg_sub (M.locate D p)]
    rw [← neg_one_smul ℝ,form_scale]
    norm_num
  · intro p
    rw [h.reproduces,sub_self]
    simp [form]

theorem nearby (p : E) {S : Set E} (s : S ∈ near D p) :
    ∃ f : Fin (n+2) → E, (∀ i, f i ∈ S) ∧ LocalTest D p (read D f) := by
  have e : finrank ℝ (Point n) = n+2 := ((h.chart p).rank.symm.trans (h.rank p))
  rw [← e]
  exact (h.chart p).nearby h.balanced_table (h.joint p) (h.lorentzian p).metric s

end Wave.Marks.Passes
end
end Theory.EventGeometry
