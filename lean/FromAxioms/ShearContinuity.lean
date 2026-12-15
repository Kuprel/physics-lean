import FromAxioms.RadialAverage

/-!
# Null translations are continuous in operator norm

Translating a compactly supported scalar function is continuous in L¹.
After integration against the shears this bounds an operator norm.
For a radial bump the original integrated operator is a nonzero scalar,
so this proves norm continuity of the shears themselves.
-/

namespace FromAxioms.ShearContinuity
open MeasureTheory Filter Topology SpinLittle ContinuousSpin LightPlane
open LittleCyclic UnitarySchur RadialAverage
open scoped Pointwise
noncomputable section

def shift (a : ℂ) (f : K) : K := ⟨fun u => f (-a + u),by fun_prop⟩

theorem compact_shift (a : ℂ) {f : K} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(shift a f)) := hf.comp_homeomorph (Homeomorph.addLeft (-a))

theorem difference {f : K} (hf : HasCompactSupport (⇑f)) (a : ℂ) :
    Tendsto (fun b => ∫ u, ‖shift b f u - shift a f u‖) (𝓝 a) (𝓝 0) := by
  obtain ⟨t,tc,ht⟩ := exists_compact_mem_nhds a
  have kc : IsCompact (tsupport f) := hf
  have c : ContinuousOn (fun b => ∫ u, ‖shift b f u - shift a f u‖) t := by
    apply continuousOn_integral_of_compact_support (tc.add kc)
    · exact (((f.continuous.comp (continuous_fst.neg.add continuous_snd)).sub
        (f.continuous.comp (continuous_const.add continuous_snd))).norm).continuousOn
    · intro b u hb out
      have z (d : ℂ) (hd : d ∈ t) : shift d f u = 0 := by
        by_contra n
        exact out ⟨d,hd,-d + u,subset_tsupport f n,add_neg_cancel_left _ _⟩
      rw [z b hb,z a (mem_of_mem_nhds ht),sub_self,norm_zero]
  simpa [ContinuousAt] using c.continuousAt ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : Unitary ↥Light H} (strong : ∀ x, Continuous fun A => V A x)

include strong in
theorem moved (b : ℂ) {f : K} (hf : HasCompactSupport (⇑f)) (x : H) :
    S V b (avg V f x) = avg V (shift b f) x := by
  unfold avg
  rw [← (S V b).integral_comp_comm (integrable strong hf x)]
  symm
  rw [← integral_add_left_eq_self _ b]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  rw [(S V b).map_smul_of_tower,show shift b f (b+u) = f u by simp [shift]]
  exact congrArg (f u • ·) (congrArg (fun T : H →L[ℂ] H => T x) (S_add (V := V) b u))

include strong in
theorem bound {f : K} (hf : HasCompactSupport (⇑f)) (a b : ℂ) :
    ‖S V b * average strong hf - S V a * average strong hf‖ ≤
      ∫ u, ‖shift b f u - shift a f u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  change ‖S V b (avg V f x) - S V a (avg V f x)‖ ≤ _
  rw [moved strong b hf,moved strong a hf,avg,avg,
    ← integral_sub (integrable strong (compact_shift b hf) x)
      (integrable strong (compact_shift a hf) x)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [← sub_smul,norm_smul,LinearIsometryEquiv.norm_map,integral_mul_const]

include strong in
theorem norm_continuous [Nontrivial H] (cyc : Cyclic V) : Continuous (S V) := by
  obtain ⟨r,c,n,eq⟩ := RadialAverage.scalar strong cyc
  let B := average strong (compact r)
  have cont : Continuous fun u => S V u * B := by
    apply continuous_iff_continuousAt.mpr
    intro a
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (difference (compact r) a)
      (fun _ => norm_nonneg _) (bound strong (compact r) a)
  have e : B = c • (1 : H →L[ℂ] H) := ContinuousLinearMap.ext eq
  apply (continuous_const (y := c⁻¹)).smul cont |>.congr
  intro u
  change c⁻¹ • (S V u * B) = _
  rw [e,mul_smul_comm,mul_one,inv_smul_smul₀ n]

end
end FromAxioms.ShearContinuity
