import FromAxioms.OrbitUnitary

/-!
# Covariance of the orbit transform

Momentum projections become multiplication by indicators. A change of
frame pulls a wave back along the shell and acts on its values by the
stabilizer. Pass from regular packets to arbitrary vectors by taking
almost-everywhere convergent subsequences.
-/

namespace FromAxioms.OrbitCovariance
open MeasureTheory Filter Topology SpinFrame SpinPoincare Wigner FrameChange
open HaarOrbit SharpMass ShellDensity OrbitValue LittleFiber FiberForm
open MomentumProjection BorelFrames FromAxioms.RegularSpace OrbitTransform
open OrbitUnitary CyclicIsometry RegularPacket
open scoped ENNReal
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : SharpMass.Action H} {h : Eligible U} {O : Orbit h}
  {k : Shell O.mass} (L : Section k)

theorem extend (V : H →L[ℂ] H) {b : Shell O.mass → Shell O.mass}
    (hb : MeasurePreserving b O.measure O.measure)
    (M : Shell O.mass → Fiber L →L[ℂ] Fiber L)
    (base : ∀ i : Index O, ∀ᵐ p ∂O.measure,
      transform L (V (original i)) p = M p (transform L (original i) (b p))) (x : H) :
    ∀ᵐ p ∂O.measure, transform L (V x) p = M p (transform L x (b p)) := by
  let S : Submodule ℂ H :=
    { carrier := {y | ∀ᵐ p ∂O.measure, transform L (V y) p = M p (transform L y (b p))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq,map_zero]
        filter_upwards [Lp.coeFn_zero (Fiber L) 2 O.measure,
          hb.quasiMeasurePreserving.ae (Lp.coeFn_zero (Fiber L) 2 O.measure)] with p u v
        rw [u,v,Pi.zero_apply,Pi.zero_apply,map_zero]
      add_mem' := fun {y z} hy hz => by
        simp only [Set.mem_ofPred_eq,map_add]
        filter_upwards [hy,hz,Lp.coeFn_add (transform L (V y)) (transform L (V z)),
          hb.quasiMeasurePreserving.ae (Lp.coeFn_add (transform L y) (transform L z))] with p a d u v
        rw [u,v,Pi.add_apply,Pi.add_apply,map_add,a,d]
      smul_mem' := fun c y hy => by
        simp only [Set.mem_ofPred_eq,map_smul]
        filter_upwards [hy,Lp.coeFn_smul c (transform L (V y)),
          hb.quasiMeasurePreserving.ae (Lp.coeFn_smul c (transform L y))] with p a u v
        rw [u,v,Pi.smul_apply,Pi.smul_apply,map_smul,a] }
  have closed : IsClosed (S : Set H) := by
    apply IsSeqClosed.isClosed
    intro f y hf hy
    have c := (transform L).continuous
    obtain ⟨σ,hσ,a⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((c.tendsto y).comp hy)).exists_seq_tendsto_ae
    obtain ⟨τ,hτ,d⟩ := (tendstoInMeasure_of_tendsto_Lp
      (((c.comp V.continuous).tendsto y).comp (hy.comp hσ.tendsto_atTop))).exists_seq_tendsto_ae
    have e : ∀ᵐ p ∂O.measure, ∀ n, transform L (V (f n)) p = M p (transform L (f n) (b p)) :=
      ae_all_iff.mpr hf
    filter_upwards [e,hb.quasiMeasurePreserving.ae a,d] with p hp u v
    exact tendsto_nhds_unique v (((M p).continuous.continuousAt.tendsto.comp
      (u.comp hτ.tendsto_atTop)).congr' (Eventually.of_forall fun n => (hp (σ (τ n))).symm))
  exact show x ∈ S from (full (starting O) closed base).symm ▸ Submodule.mem_top

theorem projection_law {s : Set Four} (hs : MeasurableSet s) (x : H) :
    ⇑(transform L (P (data h) hs x)) =ᵐ[O.measure]
      (Shell.momentum ⁻¹' s).indicator (⇑(transform L x)) := by
  classical
  let M (p : Shell O.mass) : Fiber L →L[ℂ] Fiber L :=
    if p.momentum ∈ s then ContinuousLinearMap.id ℂ _ else 0
  have e (p : Shell O.mass) (f : Waves L) :
      M p (f (id p)) = (Shell.momentum ⁻¹' s).indicator (⇑f) p := by
    by_cases a : p.momentum ∈ s <;> simp [M,Set.indicator,a]
  refine (extend L (P (data h) hs) (MeasurePreserving.id _) M ?_ x).mono
    (fun p hp => hp.trans (e p _))
  rintro ⟨⟨t,ht⟩,y⟩
  have j : P (data h) hs (original (⟨t,ht⟩,y)) = original (⟨_,hs.inter ht⟩,y) :=
    intersection _ _ _ _
  rw [j,OrbitUnitary.apply,OrbitUnitary.apply]
  filter_upwards [sample L (⟨_,hs.inter ht⟩,y),sample L (⟨t,ht⟩,y)] with p a d
  rw [a,id_eq,d]
  by_cases u : p.momentum ∈ s <;> by_cases v : p.momentum ∈ t <;> simp [M,Set.indicator,u,v]

theorem wave_action (A : Spinor) (x : space O) (p : Shell O.mass) :
    wave L (act O A x) p = rep L (residual L p A) (wave L x (A⁻¹ • p)) := by
  simp only [wave,ev,LinearMap.comp_apply,LittleFiber.action,residual_value,
    ← Module.End.mul_apply,← map_mul,mul_inv_cancel_right]

theorem frame (A : Spinor) (x : H) :
    ∀ᵐ p ∂O.measure, transform L (R U A x) p =
      rep L (residual L p A) (transform L x (A⁻¹ • p)) := by
  have inv := (shell_properties O).2.2 A⁻¹
  refine extend L (R U A).toContinuousLinearEquiv.toContinuousLinearMap inv
    (fun p => (rep L (residual L p A)).toContinuousLinearEquiv.toContinuousLinearMap) ?_ x
  rintro ⟨⟨s,hs⟩,y⟩
  have m := (move A⁻¹).continuous.measurable hs
  have j : R U A (original (⟨s,hs⟩,y)) = original (⟨_,m⟩,act O A y) := by
    change R U A (P (data h) hs y.val) = P (data h) m (R U A y.val)
    have a := Imprimitivity.covariant h (Imprimitivity.frame A⁻¹) s hs (R U A y.val)
    change P (data h) hs (R U A⁻¹ (R U A y.val)) =
      R U A⁻¹ (P (data h) m (R U A y.val)) at a
    rw [RegularPacket.R_mul,inv_mul_cancel,R_one] at a
    rw [a,RegularPacket.R_mul,mul_inv_cancel,R_one]
  change ∀ᵐ p ∂O.measure, transform L (R U A (original (⟨s,hs⟩,y))) p =
    rep L (residual L p A) (transform L (original (⟨s,hs⟩,y)) (A⁻¹ • p))
  rw [j,OrbitUnitary.apply,OrbitUnitary.apply]
  filter_upwards [sample L (⟨_,m⟩,act O A y),
    inv.quasiMeasurePreserving.ae (sample L (⟨s,hs⟩,y))] with p u v
  rw [u,v]
  have e : move A⁻¹ p.momentum = (A⁻¹ • p).momentum := rfl
  by_cases q : (A⁻¹ • p).momentum ∈ s <;> simp [Set.indicator,e,q,wave_action]
end
end FromAxioms.OrbitCovariance
