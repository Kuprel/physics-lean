import FromAxioms.RelativeModularLaw

/-!
# Transport of finite entropy

A vacuum-preserving unitary which carries M into N transports graph
trials with the same loss. In particular, the middle modular action
carries finite entropies on either side to finite entropies.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open CutEntropy MeasureTheory Real
open scoped InnerProductSpace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {a x y : H} {U : UnitaryOp H}

def carries (U : UnitaryOp H) (M N : VonNeumannAlgebra H) :=
  ∀ B ∈ M, U.conjStarAlgEquiv B ∈ N

theorem carries.complement (h : carries U.symm M N) : carries U N.commutant M.commutant := by
  intro B hb
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T ht
  have e := congrArg U.conjStarAlgEquiv
    (VonNeumannAlgebra.mem_commutant_iff.mp hb _ (h _ ht))
  have k : U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv T) = T := by
    ext x
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.apply_symm_apply]
  rwa [map_mul,map_mul,k] at e

theorem carries.loss_le (h : carries U M N) (fix : U a = a) (x : H) (r : Param) :
    residual N.toStarSubalgebra a (U x) r ≤ residual M.toStarSubalgebra a x r := by
  by_contra! e
  obtain ⟨T,ht⟩ := approx_loss (sub_pos.mpr e) M.toStarSubalgebra a x r
  let B : N.toStarSubalgebra := ⟨_,h _ T.property⟩
  have eq : loss B.val a (U x) r = loss T.val a x r := by
    have k : U.symm a = a := U.symm_apply_eq.mpr fix.symm
    change loss (U.conjStarAlgEquiv T.val) a (U x) r = _
    rw [loss,loss,← map_star,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,k,
      LinearIsometryEquiv.symm_apply_apply,← map_sub,LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  linarith only [ht,eq,minimal (a:=a) (x:=U x) (r:=r) B]

theorem FiniteAt.of_le (ha : ‖a‖ = 1) (cyc : Cyclic N.toStarSubalgebra a) (hy : ‖y‖ = 1)
    (i : FiniteAt M a x)
    (h : ∀ r, density N.toStarSubalgebra a y r ≤ density M.toStarSubalgebra a x r) :
    FiniteAt N a y := by
  let inc : Monotone (fun _ : ℝ => N.toStarSubalgebra) := monotone_const
  let G := family (A:=fun _ => N) inc a ha (fun _ => cyc)
  have c : Continuous (density N.toStarSubalgebra a y) :=
    spectral_continuity inc a ha (fun _ => cyc) continuous_subtype_val
      (fun z : States H => z.property) ⟨y,hy⟩ 0
  refine Integrable.mono' i c.aestronglyMeasurable (.of_forall fun r => ?_)
  exact (Real.norm_of_nonneg (G.nonneg ⟨y,hy⟩ 0 r)).le.trans (h r)

theorem FiniteAt.move (i : FiniteAt M a x) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (cyc : Cyclic N.toStarSubalgebra a) (h : carries U M N) (fix : U a = a) :
    FiniteAt N a (U x) := by
  have hy := (U.norm_map x).trans hx
  refine of_le ha cyc hy i fun r => ?_
  have b := h.loss_le fix x r
  rw [res_identity hy,res_identity hx,add_le_add_iff_left] at b
  exact le_of_mul_le_mul_left b r.property

theorem FiniteAt.shrink (i : FiniteAt M a x) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1)
    (cyc : Cyclic N.toStarSubalgebra a) (h : M ≤ N) : FiniteAt N a x := by
  refine of_le ha cyc hx i fun r => ?_
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ r.property.le
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact projected_mono (graph_mono (M:=M.toStarSubalgebra) (N:=N.toStarSubalgebra) h) _

theorem FiniteAt.congr (i : FiniteAt M a x) (cyc : Cyclic M.toStarSubalgebra a)
    (h : Same M.commutant y x) : FiniteAt M a y := by
  unfold FiniteAt
  rw [funext (h.density_eq cyc)]
  exact i

theorem FiniteAt.prepared (ha : ‖a‖ = 1) (cyc : Cyclic M.toStarSubalgebra a)
    (x : States H) (B : M.toStarSubalgebra) (h : x.val = B.val a) :
    FiniteAt M a x.val := by
  let inc : Monotone (fun _ : ℝ => M.toStarSubalgebra) := monotone_const
  let C := max 1 (‖B.val‖^2)
  let G := family (A:=fun _ => M) inc a ha (fun _ => cyc)
  have c : Continuous (density M.toStarSubalgebra a x.val) :=
    spectral_continuity inc a ha (fun _ => cyc) continuous_subtype_val
      (fun z : States H => z.property) x 0
  refine (integral_bound C).mono' c.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [← div_eq_mul_inv]
  refine (Real.norm_of_nonneg (G.nonneg x 0 r)).le.trans ?_
  refine le_trans (deficit_le inc a ha (fun _ => cyc) continuous_subtype_val
    (fun z : States H => z.property) (t:=0) (le_max_left 1 (‖B.val‖^2)) B h (le_max_right _ _) r) ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith only [show 0 < (r:ℝ) from r.property])

end
end FromAxioms.RelativeGraph
