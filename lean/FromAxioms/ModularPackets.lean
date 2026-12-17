import FromAxioms.SpectralBand
import FromAxioms.GraphPowers
import FromAxioms.ResolventTwice

/-!
# Bounded frequency packets for the relative modular operator

C and 1−C both have dense range for a standard pair of vectors.
Uniformly cutting off their product produces a dense family supported
away from both spectral endpoints.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

abbrev Spec (M : VonNeumannAlgebra H) (a b : H) := Space M.toStarSubalgebra a b
abbrev Φ (M : VonNeumannAlgebra H) (a b : H) := calcOp M.toStarSubalgebra a b
abbrev flow (M : VonNeumannAlgebra H) (a b : H) := powers M.toStarSubalgebra a b

theorem cont_Φ (M : VonNeumannAlgebra H) (a b : H) : Continuous (Φ M a b) :=
  cfcHom_continuous (compression_positive _ _ _).isSelfAdjoint.isStarNormal

theorem dense_C (ha : Standard M a) (b : H) : DenseRange (C M a b) := by
  let K := LinearMap.range (C M a b).toLinearMap
  have e : K.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro x hx
    have q : ⟪C M a b x,x⟫_ℂ = 0 := hx _ ⟨x,rfl⟩
    have p := compression_sq M.toStarSubalgebra a b x
    rw [show compression M.toStarSubalgebra a b = C M a b from rfl,q,
      Complex.zero_re,eq_comm,sq_eq_zero_iff,norm_eq_zero] at p
    have l := second_link ha b x
    unfold C second at l
    rw [show compression M.toStarSubalgebra a b x =
      ((graph M.toStarSubalgebra a b).starProjection (vec x 0)).ofLp.1 from rfl,p] at l
    have j : Link M.commutant a b 0 x := by simpa using l
    exact j.unique ha.swap (by simpa using link a b (M:=M.commutant) (B:=0) (zero_mem _))
  intro x
  change x ∈ K.topologicalClosure
  rw [e]
  exact mem_top

structure Packet (M : VonNeumannAlgebra H) (a b x : H) where
  seed : H
  f : C(Spec M a b,ℂ)
  q : C(Spec M a b,ℝ)
  eq : Φ M a b f seed = x
  support : ∀ w, f w ≠ 0 → 0 < value w ∧ value w < 1 ∧ q w = logValue w

def cut (M : VonNeumannAlgebra H) (a b : H) (d : ℝ) : C(Spec M a b,ℂ) :=
  ⟨fun z => ↑(max (value z*(1-value z)-d) 0),by
    have h := cont_value M.toStarSubalgebra a b
    exact Complex.continuous_ofReal.comp (((h.mul (continuous_const.sub h)).sub
      continuous_const).max continuous_const)⟩

theorem packet_cut (M : VonNeumannAlgebra H) (a b u : H) {d : ℝ} (hd : 0 < d) :
    Nonempty (Packet M a b (Φ M a b (cut M a b d) u)) := by
  let q : C(Spec M a b,ℝ) :=
    ⟨fun z => Real.log (max (1-value z) d / max (value z) d),by
      have h := cont_value M.toStarSubalgebra a b
      have t (x : ℝ) : 0 < max x d := hd.trans_le (le_max_right _ _)
      exact (((continuous_const.sub h).max continuous_const).div
        (h.max continuous_const) (fun z => (t _).ne')).log
          (fun z => (div_pos (t _) (t _)).ne')⟩
  refine ⟨u,cut M a b d,q,rfl,fun z hz => ?_⟩
  have hv : d < value z*(1-value z) := by
    by_contra! h
    exact hz (by simp [cut,max_eq_right (sub_nonpos.mpr h)])
  have h₁ : d < value z := by nlinarith [sq_nonneg (value z)]
  have h₂ : d < 1 - value z := by nlinarith [sq_nonneg (1-value z)]
  refine ⟨hd.trans h₁,sub_pos.mp (hd.trans h₂),?_⟩
  simp [q,logValue,max_eq_left h₁.le,max_eq_left h₂.le]

theorem cut_zero (M : VonNeumannAlgebra H) (a b : H) :
    Φ M a b (cut M a b 0) = C M a b * (1-C M a b) := by
  let c := coord M.toStarSubalgebra a b
  have h : cut M a b 0 = c * (1-c) := by
    ext z : 1
    have p := mul_nonneg (bounds z).1 (sub_nonneg.mpr (bounds z).2)
    unfold c
    simp only [cut,ContinuousMap.coe_mk,sub_zero,max_eq_left p,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.one_apply,real_coord]
  rw [h,map_mul,map_sub,map_one]
  unfold c Φ calcOp coord C
  rw [cfcHom_id]

theorem cut_limit (M : VonNeumannAlgebra H) (a b : H) :
    ContinuousAt (cut M a b) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun {d} hd => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hd
  apply (ContinuousMap.norm_le _ dist_nonneg).mpr
  intro z
  rw [ContinuousMap.sub_apply,dist_zero_right]
  have p := mul_nonneg (bounds z).1 (sub_nonneg.mpr (bounds z).2)
  simp only [cut,ContinuousMap.coe_mk,sub_zero,max_eq_left p,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 0 (value z*(1-value z)-d) with h|h
  · rw [max_eq_left h,sub_right_comm,sub_self,zero_sub,abs_neg]
  rw [max_eq_right h,zero_sub,abs_neg,abs_of_nonneg p]
  exact (sub_nonpos.mp h).trans (le_abs_self _)

theorem packet_product (M : VonNeumannAlgebra H) (a b u : H) :
    C M a b ((1-C M a b) u) ∈ closure {x | Nonempty (Packet M a b x)} := by
  have c : ContinuousAt (fun r => Φ M a b (cut M a b r) u) 0 :=
    ((cont_Φ M a b).continuousAt.comp (cut_limit M a b)).clm_apply continuousAt_const
  have t := c.continuousWithinAt (s := Ioi 0)
  change Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (Φ M a b (cut M a b 0) u)) at t
  rw [cut_zero,mul_apply_eq_comp] at t
  exact mem_closure_of_tendsto t (eventually_mem_nhdsWithin.mono fun _ hd => packet_cut _ _ _ _ hd)

theorem packets (ha : Standard M a) (hb : Standard M b) :
    Dense {x | Nonempty (Packet M a b x)} := by
  have h : DenseRange ⇑((1 - C M a b) : H →L[ℂ] H) := by
    rw [← C_opposite ha]
    exact dense_C hb.swap a
  have d := (dense_C ha b).comp h (C M a b).continuous
  intro x
  refine closure_minimal (s := Set.range (C M a b ∘ ⇑((1-C M a b) : H →L[ℂ] H))) ?_
    isClosed_closure (d x)
  rintro _ ⟨u,rfl⟩
  exact packet_product M a b u

end
end FromAxioms.RelativeGraph.Resolvent
