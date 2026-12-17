import FromAxioms.EvaporationQuestion
import FromAxioms.EvaporationAnchor

/-!
# Testing only fresh preparations

One unit response on an anchor gives a contraction on the input
space. The energy comparison on that anchor fixes the derivative
of the response. Varying the input in the nonnegative energy defect
shows that the derivative state saturates the contraction as well.
This is the step that allows us to test the response only on the
fresh trials, even if they are not invariant under time translation.
-/

namespace FromAxioms.EvaporationFresh
open Filter EvaporationAnchor EvaporationCollapse EvaporationOrder EvaporationProblem
open EvaporationIncoming EvaporationDynamics EvaporationAccounting EvaporationTests
open EvaporationRadiation EvaporationVerdict
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    {J : ℕ → Type} [∀ n, Fintype (J n)] {D : Theory H K J}
    {S : Setup H K J} {e : Evidence S}

private theorem tangent {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * c) : b = 0 := by
  let f (t : ℝ) := t * b + t ^ 2 * c
  have hm : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    change f 0 ≤ f t
    simpa [f] using h t
  have hd : HasDerivAt f b 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    simpa [f,Pi.add_def] using! (hi.mul_const b).add ((hi.pow 2).mul_const c)
  exact hm.hasDerivAt_eq_zero hd

private theorem real_entry (A : Hamiltonian H) {ψ v : H} (h : A.Acts ψ v) :
    (⟪ψ,v⟫_ℂ).im = 0 := by
  have he := congrArg Complex.im ((inner_conj_symm v ψ).trans (EvaporationMass.symmetric A h h))
  rw [Complex.conj_im] at he
  linarith

private theorem superposition (A : Hamiltonian H) {a ψ w v : H} (h : A.Acts a w)
    (g : A.Acts ψ v) (t : ℝ) : A.Acts (a + (t : ℂ) • ψ) (w + (t : ℂ) • v) := by
  simpa only [neg_smul,sub_neg_eq_add] using EvaporationMass.subtract A g h (-(t : ℂ))

private theorem energy_add (A : Hamiltonian H) (ℏ : ℝ) {a ψ w v : H} (h : A.Acts a w)
    (g : A.Acts ψ v) (t : ℝ) :
    A.energy ℏ (a + (t : ℂ) • ψ) =
      A.energy ℏ a + 2 * ℏ * t * (⟪w,ψ⟫_ℂ).re + t ^ 2 * A.energy ℏ ψ := by
  rw [A.energy_eq ℏ (superposition A h g t),A.energy_eq ℏ h,A.energy_eq ℏ g]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    ← EvaporationMass.symmetric A h g,← inner_conj_symm ψ w,Complex.conj_ofReal,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re]
  ring

private theorem radiation_add (hc : KernelCauchy Procedure.cutoffFirst.tail D.emission)
    (a ψ : H) (t : ℝ) (y z : K) :
    late D (a + (t : ℂ) • ψ) (a + (t : ℂ) • ψ) y z =
      late D a a y z + (t : ℂ) * late D ψ a y z +
        (t : ℂ) * (late D a ψ y z + (t : ℂ) * late D ψ ψ y z) := by
  have hh := EvaporationAnchor.channel hc
  have hl (χ : H) (x v : K) : late D (a + (t : ℂ) • ψ) χ x v =
      late D a χ x v + (t : ℂ) * late D ψ χ x v := by
    obtain ⟨A,hA⟩ := hh.columns χ v
    rw [hA,hA,hA,map_add,map_smul,inner_add_right,inner_smul_right]
  rw [hh.adjoint,hl,map_add,map_mul,Complex.conj_ofReal,← hh.adjoint,← hh.adjoint,hl,hl]

private theorem lower_add {a : H} {x u : K} (C : Column D a x) (ℏ : ℝ)
    (hu : D.outgoing.Acts x u) (ψ : H) (t : ℝ) :
    EvaporationMass.lower ℏ x u (late D (a + (t : ℂ) • ψ) (a + (t : ℂ) • ψ)) =
      D.outgoing.energy ℏ x + 2 * ℏ * t * (⟪u,C.V ψ⟫_ℂ).re +
        t ^ 2 * EvaporationMass.lower ℏ x u (late D ψ ψ) := by
  have he : ⟪u,x⟫_ℂ = ((⟪x,u⟫_ℂ).re : ℂ) := by
    rw [EvaporationMass.symmetric D.outgoing hu hu]
    exact Complex.ext rfl (real_entry _ hu)
  have hn : ⟪x,x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,C.normalized,RCLike.ofReal_one,one_pow]
  have hax : late D a a u x = ⟪u,x⟫_ℂ := by rw [C.entry,C.maps]
  rw [EvaporationMass.lower,radiation_add C.cauchy,radiation_add C.cauchy,C.hit,hax,
    C.anchored ψ u x,C.anchored ψ x x,C.entry ψ u,C.entry ψ x,he,hn,one_mul,
    D.outgoing.energy_eq ℏ hu,EvaporationMass.lower]
  simp only [← inner_conj_symm (C.V ψ) x,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.conj_re]
  ring

private theorem balance {E : Comparison S} (h : E.Physical) (hc : EnergyTight S)
    (hk : KernelCauchy Procedure.cutoffFirst.tail S.D.emission)
    {ψ : H} (hd : ψ ∈ S.D.incoming.frequency.domain) :
    Ledger S Procedure.cutoffFirst.tail id ψ :=
  hc.1.ledger hk hd (accounted_first h ψ hd).1.1 (accounted_first h ψ hd).1.2

/-- Test the outgoing energy of every input by the same bounded
matrix elements, including superpositions with the anchor. -/
theorem lower_bound {E : Comparison S} (h : E.Physical) (hc : EnergyTight S)
    (hk : KernelCauchy Procedure.cutoffFirst.tail S.D.emission) {x u : K} (hu : S.D.outgoing.Acts x u)
    {ψ : H} (hd : ψ ∈ S.D.incoming.frequency.domain) :
    EvaporationMass.lower S.c.hbar x u (late S.D ψ ψ) ≤ S.mass ψ := by
  have hl := balance h hc hk hd
  have hm := projection_below _ S.c.quantum.le hu
  rw [← hl.balance,← projection_eq]
  refine le_add_of_nonneg_of_le hl.nonnegative.1 ?_
  exact hl.visible_lub.1 ⟨⟨_,hm⟩,rfl⟩

/-- The linear term of the energy deficit must vanish. Both sides
of the resulting identity make sense even on a vector outside the
incoming domain, so density extends it there. -/
theorem first_variation {E : Comparison S} (h : E.Physical) (hc : EnergyTight S)
    {a w : H} {x u : K} (C : Column S.D a x)
    (ha : S.D.incoming.Acts a w) (hu : S.D.outgoing.Acts x u)
    (hb : S.D.outgoing.energy S.c.hbar x = S.mass a) (ψ : H) :
    (⟪w,ψ⟫_ℂ).re = (⟪u,C.V ψ⟫_ℂ).re := by
  refine S.D.incoming.selfAdjoint.dense_domain.induction
    (P := fun v => (⟪w,v⟫_ℂ).re = (⟪u,C.V v⟫_ℂ).re) ?_
    (isClosed_eq (Complex.continuous_re.comp (continuous_const.inner continuous_id))
      (Complex.continuous_re.comp (continuous_const.inner C.V.continuous))) ψ
  intro y hy
  let v := S.D.incoming.frequency ⟨y,hy⟩
  have hv : S.D.incoming.Acts y v := ⟨hy,rfl⟩
  have hl (t : ℝ) := lower_bound h hc C.cauchy hu (superposition S.D.incoming ha hv t).choose
  let b := 2 * S.c.hbar * ((⟪w,y⟫_ℂ).re - (⟪u,C.V y⟫_ℂ).re)
  let c := S.mass y - EvaporationMass.lower S.c.hbar x u (late S.D y y)
  have hz : b = 0 := by
    apply tangent (c := c)
    intro t
    have he := hl t
    rw [lower_add C _ hu,hb] at he
    simp only [Setup.mass] at he
    rw [energy_add S.D.incoming _ ha hv] at he
    dsimp only [b,c,Setup.mass]
    linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_pos (by norm_num) S.c.quantum).ne')

/-- The derivative vector must saturate the same contraction as
the anchor. It need not be in the generator domain. -/
theorem derivative_norm {E : Comparison S} (h : E.Physical) (hc : EnergyTight S) {a w : H} {x : K}
    (C : Column S.D a x) (ha : S.D.incoming.Acts a w)
    (hb : S.D.outgoing.energy S.c.hbar x = S.mass a) :
    S.D.outgoing.Acts x (C.V w) ∧ ‖C.V w‖ = ‖w‖ := by
  have hi := h.setup.past
  have hx := C.domain hi ha
  let u := S.D.outgoing.frequency ⟨x,hx⟩
  have hu : S.D.outgoing.Acts x u := ⟨hx,rfl⟩
  have he : ⟪a,w⟫_ℂ = ⟪x,u⟫_ℂ := by
    have hg := hb
    rw [Setup.mass,S.D.incoming.energy_eq _ ha,S.D.outgoing.energy_eq _ hu] at hg
    exact Complex.ext (mul_left_cancel₀ S.c.quantum.ne' hg.symm)
      ((real_entry _ ha).trans (real_entry _ hu).symm)
  have hv : S.D.outgoing.Acts x (C.V w) := by
    rw [C.frequency hi ha hu he]
    exact hu
  have ht := first_variation h hc C ha hv hb w
  have hw : (⟪w,w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hw' : (⟪C.V w,C.V w⟫_ℂ).re = ‖C.V w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hw,hw'] at ht
  exact ⟨hv,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht.symm⟩

/-- A single pure returned trial with zero terminal mass calibrates
the time translations of its column on the entire collapse sector. -/
theorem anchor_clock {E : Comparison S} (h : E.Physical) (hc : EnergyTight S) (v : Trial S.F) {x : K}
    (C : Column S.D v.ψ x) (hm : Tendsto (E.scene v).mass atTop (𝓝 0)) :
    ∀ t ψ, C.V (S.D.incoming.flow.U t ψ) = S.D.outgoing.flow.U t (C.V ψ) := by
  have hd := h.setup.domain v
  let w := S.D.incoming.frequency ⟨v.ψ,hd⟩
  have ha : S.D.incoming.Acts v.ψ w := ⟨hd,rfl⟩
  have hx := C.domain h.setup.past ha
  have hout : S.D.outgoing.Acts x (S.D.outgoing.frequency ⟨x,hx⟩) := ⟨hx,rfl⟩
  have hp (y z : K) : late S.D v.ψ v.ψ y z = ⟪y,x⟫_ℂ * ⟪x,z⟫_ℂ := by
    rw [C.anchored,C.maps]
  have hl := balance h hc C.cauchy hd
  have hm' := (cutoff_then_time (f := fun z => (S.D.emission z).residual v.ψ)
    (g := (E.scene v).mass) (fun _ ht => h.residual_limit v ht)).mpr hm
  have hb := hl.balance
  rw [tendsto_nhds_unique hl.hidden_limit hm',zero_add,hl.pure_output hout C.normalized hp] at hb
  obtain ⟨hv,hn⟩ := derivative_norm h hc C ha hb
  exact C.intertwines h.setup.past ha hv (EvaporationMass.symmetric _ hv hv) hn

/-- Norm saturation extends from translated trials to their closed
linear span, using the kernel of the bounded defect operator. -/
theorem all_states (h : S.Admissible) {a : H} {x : K} (C : Column S.D a x)
    (ht : ∀ t ψ, C.V (S.D.incoming.flow.U t ψ) = S.D.outgoing.flow.U t (C.V ψ))
    (hf : ∀ v : Trial S.F, ‖C.V v.ψ‖ = 1) (ψ : H) : ‖C.V ψ‖ = ‖ψ‖ := by
  let T : H →L[ℂ] H := C.V.adjoint.comp C.V - 1
  have hs (v : H) : v ∈ T.ker ↔ ‖C.V v‖ = ‖v‖ := by
    rw [C.saturated_iff]
    change T v = 0 ↔ _
    exact sub_eq_zero
  have hb : (⊤ : Submodule ℂ H) ≤ T.ker := by
    rw [← h.dense]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
    rintro _ ⟨t,v,rfl⟩
    rw [SetLike.mem_coe,hs,ht,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hf,v.unit]
  exact (hs ψ).mp (hb trivial)

/-- Even before knowing whether the endpoint retains probability,
one saturated column on the fresh trials suffices to construct a
complete trace and the returning isometry. -/
theorem reconstruct {E : Comparison S} (h : E.Physical) (hc : EnergyTight S)
    {ι : Type} {b : HilbertBasis ι ℂ K}
    (hi : FirstStage (I := J) b .cutoffFirst S.D.emission)
    (v : Trial S.F) {x : K} (C : Column S.D v.ψ x)
    (hm : Tendsto (E.scene v).mass atTop (𝓝 0))
    (hr : Tendsto (fun z => (S.D.emission z).remnant v.ψ) Procedure.cutoffFirst.tail (𝓝 0))
    (hs : ∀ w : Trial S.F, ‖C.V w.ψ‖ = 1) :
    Recovery S := by
  let _ := h.setup.nontrivial
  have ht := anchor_clock h hc v C hm
  have hall := all_states h.setup C ht hs
  let V : H →ₗᵢ[ℂ] K := ⟨C.V.toLinearMap,hall⟩
  have hrec : Recovers Procedure.cutoffFirst.tail S.D.emission
      S.D.incoming.flow.U S.D.outgoing.flow.U := by
    apply (recovers_iff_endpoint _ _ (matrix _ C.cauchy)
      (r := fun _ => 0) (fun ψ _ => C.no_flag (hall ψ) hr)).mpr
    exact ⟨fun _ _ => rfl,V,ht,fun ψ => C.row (hall ψ)⟩
  have hf := track_of_recovery b hrec
  let e : Evidence S := ⟨E,.cutoffFirst,ι,b⟩
  exact ⟨e,⟨h,certify_first hi hf,accounted_first h⟩,(returns_iff _ _ hf).mpr hrec⟩

/-- A single fresh trial supplies the mass and remnant tests.
Only fresh preparations appear in the transition tests. -/
theorem criterion (h : Valid e) (hc : EnergyTight S) (v : Trial S.F) :
    Unitary S e.order ↔
      Tendsto (e.calibration.scene v).mass atTop (𝓝 0) ∧
      Tendsto (fun z => (S.D.emission z).remnant v.ψ) Procedure.cutoffFirst.tail (𝓝 0) ∧
      ∃ x : K, ‖x‖ = 1 ∧ late S.D v.ψ v.ψ x x = 1 ∧
        ∀ w : Trial S.F, ∃ y : K, ‖y‖ = 1 ∧ late S.D w.ψ v.ψ y x = 1 := by
  let _ := h.physical.setup.nontrivial
  have hf := h.limits.tracked_first
  constructor
  · intro hu
    obtain ⟨hr,V,_,hV⟩ := (endpoint _ _ hf).mp (h.order.mp hu)
    have he (ψ : H) (hn : ‖ψ‖ = 1) : ⟪V ψ,V ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K,V.norm_map,hn,RCLike.ofReal_one,one_pow]
    have hp (w : Trial S.F) : late S.D w.ψ v.ψ (V w.ψ) (V v.ψ) = 1 := by
      rw [late,hV,he _ w.unit,he _ v.unit,one_mul]
    refine ⟨EvaporationMass.mass_zero h hu v, ?_, V v.ψ,(V.norm_map _).trans v.unit,hp v,
      fun w => ⟨V w.ψ,(V.norm_map _).trans w.unit,hp w⟩⟩
    simpa only [hr v.ψ v.unit] using hf.remnant_limit v.ψ v.unit
  · rintro ⟨hm,hr,x,hx,hh,hw⟩
    obtain ⟨C⟩ := Column.exists_of_hit hf.matrix_cauchy v.unit hx hh
    have hsat (w : Trial S.F) : ‖C.V w.ψ‖ = 1 := by
      obtain ⟨y,hy,hh'⟩ := hw w
      rw [C.aligned w.unit hy hh',hy]
    exact h.order.mpr (recovery_fixed.mp
      (reconstruct h.physical hc h.limits.continuum v C hm hr hsat)).2

end
end FromAxioms.EvaporationFresh
