import FromAxioms.PacketPowers
import FromAxioms.ImaginaryUnique
import FromAxioms.ModularGraph

/-!
# The analytic generator of the graph powers

An orbit on a spectral packet continues through every bounded strip.
Uniform convergence on the two edges gives the full imaginary-time
relation. Uniqueness also gives the reciprocal group of the commutant.
-/
namespace FromAxioms.RelativeGraph.Resolvent
noncomputable section
open DoubleCommutant Submodule Set
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {a b c x y u v : H} {B X Y : H →L[ℂ] H}

open ModularSpectrum Filter Topology StripIntegral

open ImaginaryTime ModularStrip

theorem Packet.imaginary (p : Packet M a b x) :
    Imaginary (flow M a b) x (p.atTime 1) := by
  intro v
  let F := fun z : ℂ => ⟪v,p.atTime z⟫_ℂ
  have d : Differentiable ℂ F := (innerSL ℂ v).differentiable.comp
    (p.diff.clm_apply (differentiable_const _))
  obtain ⟨A,_,hA⟩ := p.bound
  refine ⟨F,⟨⟨d.differentiableOn,d.continuous.continuousOn⟩,‖v‖*(A*‖x‖),fun z hz => ?_⟩,
    fun t => congrArg (inner ℂ v) (p.time t),
    fun t => congrArg (inner ℂ v) (p.shift 1 t)⟩
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((p.oper z).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hA _ (by rw [abs_of_nonneg (show 0 ≤ z.re from hz.1)];exact hz.2)

theorem Packet.endpoints (ha : Standard M a) (p : Packet M a b x) :
    Imaginary (flow M a b) (C M a b x) (x-C M a b x) := by
  have e := p.compress.next 0
  rw [zero_add,p.compress.zero] at e
  obtain ⟨y,j,k⟩ := (link_iff ha).mpr e
  have r := j.unique ha (first_link M a b x)
  rw [r] at k
  rw [← k.unique ha.swap (second_link ha b x)]
  exact p.compress.imaginary

theorem uniform_orbit (F : Stone.Flow H) (v : H)
    {f : ℕ → H} (l : Tendsto f atTop (𝓝 x)) :
    TendstoUniformly (fun n t => ⟪v,F.U t (f n)⟫_ℂ)
      (fun t => ⟪v,F.U t x⟫_ℂ) atTop := by
  refine ModularGraph.uniform (b:=fun n => ‖v‖ * ‖x-f n‖)
    (by simpa using (ModularGraph.norm_diff l).const_mul ‖v‖) (fun n t => ?_)
  rw [← inner_sub_right,← map_sub]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem implements (ha : Standard M a) (hb : Standard M b) :
    Implements (flow M a b) (C M a b) := by
  intro x v
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (packets ha hb x)
  have l := ((C M a b).continuous.tendsto _).comp lim
  exact Boundary.limit (fun n => (hu n).some.endpoints ha v)
    (uniform_orbit _ v l) (uniform_orbit _ v (lim.sub l))

theorem opposite (ha : Standard M a) (hb : Standard M b) (s : ℝ) :
    (flow M.commutant b a).U s = (flow M a b).U (-s) := by
  have r := implements hb.swap ha.swap
  rw [C_opposite ha] at r
  exact ImaginaryTime.unique r (implements ha hb).backward s

theorem fixed (ha : Standard M a) (t : ℝ) : (flow M a a).U t a = a := by
  have e := (link_iff (b:=a) (x:=a) (y:=a) ha).mp
    ⟨a,by simpa using link a a (M:=M) (B:=1) (one_mem _),
      by simpa using link a a (M:=M.commutant) (B:=1) (one_mem _)⟩
  have h := implements ha ha (a+a)
  rw [e,add_sub_cancel_right] at h
  exact ImaginaryTime.fixed h t

end
end FromAxioms.RelativeGraph.Resolvent
