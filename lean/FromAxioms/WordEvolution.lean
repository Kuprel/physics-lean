import FromAxioms.WordTensor

/-!
# Tensor powers of a one-particle unitary

The isometry is first specified on elementary tensors of arbitrary length.
It extends uniquely to the Hilbert sum, where the time dependence remains
strongly continuous even for an unbounded one-particle generator.
-/

namespace FromAxioms.WordEvolution
noncomputable section
open DiagonalEnergy ExchangeSpace WordTensor Stone Filter Topology

variable {M : Type*}

theorem exists_lift (V : Space M ≃ₗᵢ[ℂ] Space M) :
    ∃ T : Full M ≃ₗᵢ[ℂ] Full M, ∀ l, T (tensor l) = tensor (l.map V) := by
  obtain ⟨A, ha⟩ := CyclicIsometry.extension tensor (fun l => tensor (l.map V))
    (total M) (gram V)
  have hs : Function.Surjective A := by
    suffices LinearMap.range A.toLinearMap = ⊤ from LinearMap.range_eq_top.mp this
    refine CyclicIsometry.full (total M) A.isometry.isClosedEmbedding.isClosed_range fun l => ?_
    refine ⟨tensor (l.map V.symm), ?_⟩
    change A _ = _
    rw [ha, List.map_map]
    simp
  exact ⟨LinearIsometryEquiv.ofSurjective A hs, ha⟩

def lift (V : Space M ≃ₗᵢ[ℂ] Space M) : Full M ≃ₗᵢ[ℂ] Full M :=
  (exists_lift V).choose

theorem lift_tensor (V : Space M ≃ₗᵢ[ℂ] Space M) (l) :
    lift V (tensor l) = tensor (l.map V) :=
  (exists_lift V).choose_spec l

variable (F : Flow (Space M))

theorem cont_tensor (l : List (Space M)) :
    Continuous (fun t => lift (F.U t) (tensor l)) := by
  simp_rw [lift_tensor]
  induction l with
  | nil => exact continuous_const
  | cons v l ih =>
    simp only [List.map_cons, tensor]
    exact ((bilinear (M := M)).continuous.comp (F.strong v)).clm_apply ih

theorem cont (x : Full M) : Continuous (fun t => lift (F.U t) x) := by
  classical
  have h : TendstoUniformly
      (fun (s : Finset (List M)) t => lift (F.U t) (∑ w ∈ s, ket w (x w)))
      (fun t => lift (F.U t) x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have lim : Tendsto (fun s : Finset (List M) => ∑ w ∈ s, ket w (x w)) atTop (𝓝 x) :=
      lp.hasSum_single (by simp) x
    filter_upwards [Metric.tendsto_nhds.mp lim ε hε] with s hs t
    rw [(lift (F.U t)).isometry.dist_eq, dist_comm]
    exact hs
  apply h.continuous
  apply Eventually.frequently
  filter_upwards with s
  simp_rw [map_sum]
  apply continuous_finsetSum
  intro w _
  have hw : ket w (x w) = x w • ket w 1 := by
    apply lp.ext
    funext z
    by_cases e : z = w
    · subst z; simp [ket]
    simp [ket, Pi.single_eq_of_ne e]
  simp_rw [hw, map_smul, ← coordinates]
  exact (continuous_const (y := x w)).smul (cont_tensor F (w.map (fun i => ket i 1)))

def flow : Flow (Full M) where
  U t := lift (F.U t)
  zero := CyclicIsometry.determine (total M)
    (A := (lift (F.U 0)).toLinearIsometry) (B := LinearIsometry.id) (by
      intro l
      change lift (F.U 0) (tensor l) = tensor l
      rw [lift_tensor, show ⇑(F.U 0) = id from funext F.zero, List.map_id])
  add s t := CyclicIsometry.determine (total M)
    (A := (lift (F.U (s+t))).toLinearIsometry)
    (B := (lift (F.U s)).toLinearIsometry.comp (lift (F.U t)).toLinearIsometry) (by
      intro l
      change lift _ (tensor l) = lift (F.U s) (lift (F.U t) (tensor l))
      rw [lift_tensor, lift_tensor, lift_tensor, List.map_map,
        show ⇑(F.U (s+t)) = ⇑(F.U s) ∘ ⇑(F.U t) from funext (F.add s t)])
  strong := cont F

theorem action (l : List (Space M)) (t : ℝ) :
    (flow F).U t (tensor l) = tensor (l.map (F.U t)) := lift_tensor _ _

end
end FromAxioms.WordEvolution
