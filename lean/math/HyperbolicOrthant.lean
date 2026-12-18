import math.HyperbolicJetEnergy

/-!
# Recovering a point value by integrating over a lower orthant
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {K : Set Space} {f : Scalar}

theorem split_three {F : Space → ℝ} (hf : Integrable F) (p : Space) :
    (∫ x in Iic p, F x) =
    ∫ s in Iic (p 0), ∫ y in Iic ![p 1,p 2], F (Fin.cons s y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (n:=2) (fun _ => ℝ) 0).symm
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_piFinSuccAbove (n:=2) (α:=fun _ => ℝ) (fun _ => volume) 0).symm
  have ev (y : ℝ × (Fin 2 → ℝ)) : e y = (Fin.cons y.1 y.2 : Space) := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_zero,cast_eq]
  have eq : e ⁻¹' Iic p = Iic (p 0) ×ˢ Iic ![p 1,p 2] := by
    ext y
    simp only [mem_preimage,ev,mem_Iic,mem_prod,Pi.le_def,Fin.forall_fin_succ]
    simp
    intro _ _
    rfl
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding,eq]
  have hi : Integrable (fun x => F (e x)) (volume.prod volume) :=
    he.integrable_comp_of_integrable hf
  rw [Measure.volume_eq_prod,setIntegral_prod _ hi.integrableOn]
  simp_rw [ev]

theorem split_two {F : (Fin 2 → ℝ) → ℝ} (hf : Integrable F) (a b : ℝ) :
    (∫ y in Iic ![a,b], F y) = ∫ s in Iic a, ∫ t in Iic b, F ![s,t] := by
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have he : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have ev (y : ℝ × ℝ) : e y = ![y.1,y.2] := by
    funext i
    fin_cases i <;> rfl
  have eq : e ⁻¹' Iic ![a,b] = Iic a ×ˢ Iic b := by
    ext y
    simp only [mem_preimage,ev,mem_Iic,mem_prod,Pi.le_def,Fin.forall_fin_succ]
    simp
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding,eq]
  have hi : Integrable (fun x => F (e x)) (volume.prod volume) :=
    he.integrable_comp_of_integrable hf
  rw [Measure.volume_eq_prod,setIntegral_prod _ hi.integrableOn]
  simp_rw [ev]

theorem orthant (hk : IsCompact K) (hf : Localized K f) (p : Space) (t) :
    (∫ x in Iic p, f (t,x)) =
    ∫ x in Iic (p 0), ∫ y in Iic (p 1), ∫ z in Iic (p 2), f (t,![x,y,z]) := by
  rw [split_three (hf.integrable hk t)]
  congr 1
  funext x
  have c : Continuous fun y : Fin 2 → ℝ => f (t,Fin.cons x y) := by
    apply hf.smooth.continuous.comp
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (continuous_const (X:=Fin 2 → ℝ) (y:=x))
    · simpa using (continuous_apply j : Continuous fun y : Fin 2 → ℝ => y j)
  have i : Integrable fun y : Fin 2 → ℝ => f (t,Fin.cons x y) := by
    refine c.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (hk.image (show Continuous (fun q : Space => fun j : Fin 2 => q j.succ) from
        continuous_pi fun _ => continuous_apply _)) (fun y hy => hf.outside _ ?_))
    exact fun h => hy ⟨Fin.cons x y,h,by funext j; simp⟩
  exact split_two i _ _

theorem line_integral (hk : IsCompact K) (hf : Localized K f)
    (p : Event) (k : Index) (b : ℝ) :
    (∫ s in Iic b, dir (axis k) f (p + s • axis k)) = f (p + b • axis k) := by
  let F := fun s : ℝ => f (p + s • axis k)
  have hs : ContDiff ℝ 1 F := (hf.smooth.of_le (by simp)).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hc : HasCompactSupport F := by
    apply HasCompactSupport.intro
      (hk.image (show Continuous (fun q : Space => q k - p.2 k) from
        (continuous_apply k).sub continuous_const))
    intro x hx
    exact hf.outside _ (fun hy => hx ⟨_,hy,by simp [axis]⟩)
  have h (s) : deriv F s = dir (axis k) f (p + s • axis k) :=
    (move_derivative hf.smooth p k s).deriv
  simp_rw [← h]
  exact hc.integral_Iic_deriv_eq hs b

theorem recover (hk : IsCompact K) (hf : Localized K f) (t) (p : Space) :
    (∫ x in Iic p, jet [2,1,0] f (t,x)) = f (t,p) := by
  have ez (x y z : ℝ) :
      (t,![x,y,(0:ℝ)]) + z • axis 2 = (t,![x,y,z]) := by
    ext i <;> first | (fin_cases i <;> simp [axis,Matrix.vecHead,Matrix.vecTail]) | simp [axis]
  have ey (x y z : ℝ) :
      (t,![x,(0:ℝ),z]) + y • axis 1 = (t,![x,y,z]) := by
    ext i <;> first | (fin_cases i <;> simp [axis,Matrix.vecHead,Matrix.vecTail]) | simp [axis]
  have ex (x y z : ℝ) :
      (t,![(0:ℝ),y,z]) + x • axis 0 = (t,![x,y,z]) := by
    ext i <;> first | (fin_cases i <;> simp [axis,Matrix.vecHead,Matrix.vecTail]) | simp [axis]
  have z (x y) := line_integral hk (hf.jets hk [1,0]) (t,![x,y,0]) 2 (p 2)
  have y (x) := line_integral hk (hf.jets hk [0]) (t,![x,0,p 2]) 1 (p 1)
  have x := line_integral hk hf (t,![0,p 1,p 2]) 0 (p 0)
  simp only [ez,ey,ex,jet_cons,jet_nil] at z y x
  rw [orthant hk (hf.jets hk _) p t]
  simp_rw [jet_cons,jet_nil,z,y,x]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The free parameter allows the estimate to scale linearly even for
a small forcing term. -/
theorem point_bound (hk : IsCompact K) (hf : Localized K f) (t x) {b : ℝ} (hb : 0 ≤ b) :
    b*|f (t,x)| ≤ volume.real K * b^2 + mass t (jet [2,1,0] f) := by
  let g := jet [2,1,0] f
  have hg : Localized K g := hf.jets hk _
  have hi := (hg.integrable hk t).abs
  have he : (∫ y in K, |g (t,y)|) = ∫ y, |g (t,y)| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hg.outside (t,y) hy])
  have he' : (∫ y in K, g (t,y) * g (t,y)) = mass t g :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hg.outside (t,y) hy])
  rw [← recover hk hf t x]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _))) hb).trans ?_
  change b * (∫ y, |g (t,y)|) ≤ volume.real K * b^2 + mass t g
  have ci : Integrable (fun _ : Space => b^2) (volume.restrict K) :=
    integrableOn_const hk.measure_lt_top.ne
  rw [← he,← integral_const_mul,← he',← smul_eq_mul,← setIntegral_const,
    ← integral_add ci (hg.square hk t).integrableOn]
  apply integral_mono (hi.integrableOn.const_mul b)
    (ci.add (hg.square hk t).integrableOn)
  intro y
  simp only [Pi.add_apply]
  nlinarith [sq_abs (g (t,y)),sq_nonneg (b - |g (t,y)|),sq_nonneg b,sq_nonneg (g (t,y))]

variable {ι : Type} [Fintype ι] {u : Vector ι} {n : ℕ}

theorem uniform_points (hk : IsCompact K) (hu : ∀ i, Localized K (u i))
    {t M b : ℝ} (hb : 0 < b) (he : energy (n+3) u t ≤ M*b^2) :
    Cap n u t ((volume.real K + M)*b) := by
  intro i w hw x
  have hv : (2::1::0::w).length ≤ n+3 := by simp; omega
  apply le_of_mul_le_mul_left _ hb
  refine (point_bound hk ((hu i).jets hk w) t x hb.le).trans ?_
  refine (add_le_add le_rfl ((component u t i hv).trans he)).trans ?_
  exact le_of_eq (by ring)

end
end Theory.Hyperbolic
