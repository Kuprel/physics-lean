import FromAxioms.GraphPowers

/-!
# Unitary covariance of graph powers

Conjugating the algebra and transporting both vectors takes the entire
relative graph to the new graph. Use the uniqueness of orthogonal
projection, functoriality of the continuous functional calculus, and
strong convergence of the phases, including for nonfaithful states.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Submodule Set Filter Topology
open scoped InnerProductSpace ClosedSubmodule

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : H ≃ₗᵢ[ℂ] K} {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

def Matches (U : H ≃ₗᵢ[ℂ] K) (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :=
  ∀ T, U.conjStarAlgEquiv T ∈ N ↔ T ∈ M

namespace Matches

theorem symm (h : Matches U M N) : Matches U.symm N M := by
  intro T
  simpa only [← LinearIsometryEquiv.symm_conjStarAlgEquiv,
    StarAlgEquiv.apply_symm_apply] using (h (U.conjStarAlgEquiv.symm T)).symm

theorem opposite (h : Matches U M N) : Matches U M.commutant N.commutant := by
  intro T
  rw [VonNeumannAlgebra.mem_commutant_iff,VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro k S hs
    apply U.conjStarAlgEquiv.injective
    rw [map_mul,map_mul]
    exact k _ ((h S).mpr hs)
  intro k S hs
  obtain ⟨B,rfl⟩ := U.conjStarAlgEquiv.surjective S
  have e := congrArg U.conjStarAlgEquiv (k B ((h B).mp hs))
  rw [map_mul,map_mul] at e
  exact e

def lift (U : H ≃ₗᵢ[ℂ] K) (z : Pair H) := vec (U z.ofLp.1) (U z.ofLp.2)

theorem lift_mem (h : Matches U M N) {a x : H} {z : Pair H}
    (hz : z ∈ graph M.toStarSubalgebra a x) :
    lift U z ∈ graph N.toStarSubalgebra (U a) (U x) := by
  have c : Continuous (lift U) := vec_cont
    (U.continuous.comp (continuous_fst.comp flat.continuous))
    (U.continuous.comp (continuous_snd.comp flat.continuous))
  have incl : (graph M.toStarSubalgebra a x : Set (Pair H)) ⊆
      lift U ⁻¹' (graph N.toStarSubalgebra (U a) (U x) : Set (Pair K)) := by
    apply closure_minimal _ ((isClosed_topologicalClosure _).preimage c)
    intro y hy
    obtain ⟨T,rfl⟩ := realized (M:=M.toStarSubalgebra) (a:=a) (x:=x) hy
    let B : N.toStarSubalgebra := ⟨_,(h _).mpr T.property⟩
    have e : lift U (direct M.toStarSubalgebra a T x) = direct N.toStarSubalgebra (U a) B (U x) := by
      simp [lift,direct,vec,B,← map_star]
    change lift U (direct M.toStarSubalgebra a T x) ∈ graph N.toStarSubalgebra (U a) (U x)
    rw [e]
    exact generator B
  exact @incl z hz

theorem lift_orth (h : Matches U M N) {a x : H} {z : Pair H}
    (hz : z ∈ (graph M.toStarSubalgebra a x)ᗮ) :
    lift U z ∈ (graph N.toStarSubalgebra (U a) (U x))ᗮ := by
  apply (mem_orthogonal' _ _).mpr
  intro w hw
  have k := h.symm.lift_mem hw
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply] at k
  have e := (mem_orthogonal' _ _).mp hz _ k
  simp only [lift,vec,WithLp.prod_inner_apply,ClosedSubmodule.inner_real_eq_re_inner,
    LinearIsometryEquiv.inner_map_eq_flip] at e ⊢
  exact e

theorem conjugate (h : Matches U M N) (a x : H) :
    U.conjStarAlgEquiv (compression M.toStarSubalgebra a x) =
      compression N.toStarSubalgebra (U a) (U x) := by
  let L := graph M.toStarSubalgebra a x
  let R := graph N.toStarSubalgebra (U a) (U x)
  apply ContinuousLinearMap.ext
  intro y
  let b := vec (U.symm y) 0
  have k := h.lift_orth (sub_starProjection_mem_orthogonal (K:=L) b)
  have e : lift U (b-L.starProjection b) = vec y 0 - lift U (L.starProjection b) := by
    apply WithLp.ofLp_injective
    simp [b,vec,lift]
  rw [e,← R.starProjection_apply_eq_zero_iff,map_sub,
    starProjection_eq_self_iff.mpr (h.lift_mem (L.starProjection_apply_mem b))] at k
  exact congrArg (fun z : Pair K => z.ofLp.1) (sub_eq_zero.mp k).symm

end Matches

namespace ModularSpectrum

def waveApprox (n : ℕ) (t : ℝ) (z : ℂ) :=
  SpectralPhases.wave (damped (level n : ℝ)⁻¹ z.re) t

theorem waveCont (M : Algebra H) (a x : H) (n : ℕ) (t : ℝ) :
    ContinuousOn (waveApprox n t) (spectrum ℂ (compression M a x)) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (SpectralPhases.phase (frequency M a x) n t).continuous

theorem power_limit (M : Algebra H) (a x y : H) (t : ℝ) :
    Tendsto (fun n => cfc (waveApprox n t) (compression M a x) y)
      atTop (𝓝 ((powers M a x).U t y)) := by
  simp only [fun n => cfc_apply (waveApprox n t) _ (compression_positive M a x).isSelfAdjoint.isStarNormal
    (waveCont M a x n t)]
  exact SpectralPhases.limit (calcOp M a x) (frequency M a x) t y

theorem intertwine (h : Matches U M N) (a x y : H) (t : ℝ) :
    U ((powers M.toStarSubalgebra a x).U t y) =
      (powers N.toStarSubalgebra (U a) (U x)).U t (U y) := by
  apply tendsto_nhds_unique (U.continuous.continuousAt.tendsto.comp
    (power_limit M.toStarSubalgebra a x y t))
  refine (power_limit N.toStarSubalgebra (U a) (U x) (U y) t).congr (fun n => ?_)
  have k : Continuous U.conjStarAlgEquiv := by
    change Continuous (fun T : H →L[ℂ] H => U.conjStarAlgEquiv T)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    fun_prop
  have e := StarAlgHomClass.map_cfc (S:=ℂ) U.conjStarAlgEquiv (waveApprox n t)
    (compression M.toStarSubalgebra a x) (waveCont _ _ _ n t) k
    (compression_positive _ _ _).isSelfAdjoint.isStarNormal
    (by rw [h.conjugate];exact (compression_positive _ _ _).isSelfAdjoint.isStarNormal)
  rw [h.conjugate] at e
  rw [← e,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

end ModularSpectrum
end
end FromAxioms.RelativeGraph
