import FromAxioms.ScatteringSources

/-!
# Identifying a long-range source and testing a deflection

Screen readings need only approach the isolated channel at each fixed
separation. A single transverse change of polarization description measures
the mismatch in a collision. The remaining comparisons are consequences.
-/
namespace FromAxioms
noncomputable section
open SourceNode PhysicalConsequences PhysicalInputs Forces QEDScattering
  Filter Set Topology Matrix

variable {P S ι : Type*} {T : StaticTest P S} {g : ι → ℝ} {meet : ι → ι → Prop}

/-- A26 for isolating the proposed channel. Admissible screens can
approximate its calibrated response using finitely many species at each
large separation. Neither a perfect screen nor a finite species universe
is required. -/
def SourceNode.A26.isolation (T : StaticTest P S) (g : ι → ℝ) : Prop :=
  ∀ᶠ r in atTop, ∃ (s : Finset ι) (k : ι → ℝ),
    (∑ i ∈ s, g i * k i) ∈ closure ((fun b => T.screened T.pair b r) ''
      {b | T.admissible T.pair b r})

namespace ChannelReadings

/-- The shield inequality passes to limits without dividing by a
possibly vanishing or signed bare acceleration. -/
theorem static_response (shield : A26 T) (isolate : A26.isolation T g) :
    StaticResponse T g := by
  obtain ⟨η,hη,bound⟩ := shield
  intro zero
  filter_upwards [isolate,eventually_gt_atTop (clearance T)] with r hr far
  obtain ⟨s,k,hs⟩ := hr
  let C := {y : ℝ | η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * y}
  have hc : IsClosed C := isClosed_le continuous_const (continuous_const.mul continuous_id)
  have sub : (fun b => T.screened T.pair b r) '' {b | T.admissible T.pair b r} ⊆ C := by
    rintro _ ⟨b,hb,rfl⟩
    exact bound b r far hb
  have h : η * (T.bare T.pair r)^2 ≤ T.bare T.pair r * (∑ i ∈ s, g i * k i) :=
    closure_minimal sub hc hs
  by_contra nz
  exact (mul_pos hη (sq_pos_of_ne_zero nz)).not_ge (by simpa [zero] using h)

theorem nonzero (power : A25 T) (shield : A26 T) (isolate : A26.isolation T g) :
    HasSource g :=
  has_source T g power (static_response shield isolate)

/-- The two coordinate descriptions differ in one transverse direction. -/
def transverse : Four := ![0,0,1,0]

theorem transverse_allowed : minkowski transverse qUp = 0 := by
  simp [transverse,qUp,minkowski_vec]

def factor (a b E F k θ : ℝ) (ε : Four → Four → ℝ) :=
  soft2 minkowski ![-1,-1,1,1] ![a,b,a,b]
    ![pA E k,pB F k,pA' E k θ,pB' F k θ] qUp ε

theorem difference {E F : ℝ} (he : 0 < E) (hf : 0 < F)
    (a b k θ : ℝ) (ε : Four → Four → ℝ) :
    factor a b E F k θ (shift2 minkowski qUp transverse ε) =
      factor a b E F k θ ε + 2 * ((a-b) * (k * Real.sin θ)) := by
  unfold factor
  rw [soft2_shift minkowski minkowski_symm _ _ _ _ (hq_up E F k θ he hf)]
  simp [transverse,minkowski_apply,Fin.sum_univ_four,pA,pB,pA',pB']
  ring

/-- A small signed probe of a binary outcome around probability one half. -/
def probeSlope (p : ℝ → ℝ) (t : ℝ) := (p t - 1/2) / t

end ChannelReadings

open ChannelReadings

/-- Each available link has a measured deflection and a calibrated
binary reading in two descriptions of that same experiment. Only one
carrier direction, one polarization and one shift are tested. Agreement
of the probabilities is the general A19 rule. -/
def SourceNode.A19.collision (g : ι → ℝ) (meet : ι → ι → Prop)
    (p : Bool → ι × ι → ℝ → ℝ) : Prop :=
  (∀ f ij t, p f ij t ∈ Icc (0:ℝ) 1) ∧
  ∀ i j, meet i j → ∃ (E F k θ : ℝ) (ε : Four → Four → ℝ),
    0 < E ∧ 0 < F ∧ k ≠ 0 ∧ Real.sin θ ≠ 0 ∧
    Tendsto (probeSlope (p false (i,j))) (𝓝[>] 0) (𝓝 (factor (g i) (g j) E F k θ ε)) ∧
    Tendsto (probeSlope (p true (i,j))) (𝓝[>] 0)
      (𝓝 (factor (g i) (g j) E F k θ (shift2 minkowski qUp transverse ε)))

namespace ChannelReadings
variable {p : Bool → ι × ι → ℝ → ℝ}

/-- A19 identifies the slopes. The nonzero transverse transfer fixes
the two couplings, so all shifts pass in both directions at the very
same measured momenta. -/
theorem collision_tests (same : A19 p) (data : A19.collision g meet p) :
    CollisionTests g meet := by
  intro i j link
  obtain ⟨E,F,k,θ,ε,he,hf,hk,hθ,h₀,h₁⟩ := data.2 i j link
  rw [show p true (i,j) = p false (i,j) from funext (same true false (i,j))] at h₁
  have eq := tendsto_nhds_unique h₁ h₀
  rw [difference he hf] at eq
  have z : 2 * ((g i-g j) * (k * Real.sin θ)) = 0 := by linarith
  have ab := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (by norm_num))).resolve_right (mul_ne_zero hk hθ))
  have both := (equivalence_principle_iff E F k θ (g i) (g j) he hf hk hθ).mpr ab
  refine ⟨E,F,k,θ,he,hf,hk,hθ,?_⟩
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · exact both.1
  · exact both.2

/-- Connectivity is still an independent requirement. -/
theorem universal (power : A25 T) (shield : A26 T) (isolate : A26.isolation T g)
    (same : A19 p) (data : A19.collision g meet p) (connected : ConnectedSpecies meet) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, g i = c :=
  universal_on_connected_species g (nonzero power shield isolate) meet connected
    (collision_tests same data)

/-- A nonzero inverse-square signal and an actual deflected link can
satisfy the new clauses together. The two labels denote distinct species. -/
theorem example_pair :
    let g : Bool → ℝ := fun _ => 1
    let p : Bool → Bool × Bool → ℝ → ℝ := fun _ _ _ => 1/2
    A25 PhotonSource.pair ∧ A26 PhotonSource.pair ∧ A26.isolation PhotonSource.pair g ∧
    A19 p ∧ A19.collision g (fun i j => i ≠ j) p := by
  refine ⟨PhotonSource.neutral_pair.2.2.1,PhotonSource.neutral_pair.2.2.2,?_,
    fun _ _ _ _ => rfl,?_,?_⟩
  · filter_upwards with r
    refine ⟨{true},fun _ => r⁻¹ ^ 2,subset_closure ?_⟩
    exact ⟨(),trivial,by simp [PhotonSource.pair]⟩
  · intros
    norm_num
  · intro i j _
    refine ⟨2,2,1,Real.pi/2,0,by norm_num,by norm_num,one_ne_zero,
      by simp,?_⟩
    rw [difference (by norm_num : (0:ℝ) < 2) (by norm_num)]
    have hs : probeSlope (fun _ => 1/2) = fun _ => 0 := by funext t; simp [probeSlope]
    rw [hs]
    simp [factor,soft2]

end ChannelReadings
end
end FromAxioms
