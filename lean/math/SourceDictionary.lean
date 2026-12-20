import math.SourceWords

/-!
# Recovering a cyclic Hamiltonian dictionary from weak sources

The hypotheses are checked on each system separately. The sole
comparison uses vacuum amplitudes of real tests, in any open time
window and along strengths accumulating at zero. With spatial tests
everywhere this comparison is equivalent to the full dictionary
for these bounded observables, including arbitrary complex sources.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open CyclicDictionary CyclicIsometry HamiltonianDictionary Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

variable {X H K I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    {v : H} {w : K} {a b : ℝ} {D : Set X} {d : I → X} {adj : I → I}

/-- The numbers where the amplitudes agree may depend on the real test. -/
def Weak (S : Set (ℝ × X)) (Z W : Source X → ℂ) :=
  ∀ (g : ℝ × X → ℝ) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g), tsupport g ⊆ S →
    ∃ᶠ r : ℝ in 𝓝[≠] (0:ℝ), Z (scale (realTest hg hk) r) = W (scale (realTest hg hk) r)

theorem Weak.complex {S : Set (ℝ × X)} {Z W : Source X → ℂ} (h : Weak S Z W) :
    LocalAgreement S Z W := by
  intro g hg hk hs
  have k : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun e => ht (Complex.ofReal_eq_zero.mp e)
  exact k.frequently (h g hg hk hs)

/-- Cyclicity allows both time translations and the sampled observables. -/
structure Sector (F : Stone.Flow H) (A : X → H →L[ℂ] H) (v : H) (d : I → X)
    (adj : I → I) : Prop where
  continuous : Continuous A
  spectral : TimeEdge.Admissible F
  fixed : ∀ t, F.U t v = v
  paired : Paired (observe A d) adj
  total : Total (word (alphabet F A d) v)

omit [NormedSpace ℝ X] [CompleteSpace H] in
theorem Sector.all_paired (h : Sector F A v d adj) :
    Paired (alphabet F A d) (Sum.map Neg.neg adj) := by
  rintro (t|i)
  · exact HamiltonianDictionary.paired F t
  · exact h.paired i

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace H] in
theorem total_of_observables (F : Stone.Flow H)
    (h : Total (word (observe A d) v)) : Total (word (alphabet F A d) v) := by
  intro y hy
  apply h
  intro l
  have e : word (alphabet F A d) v (l.map Sum.inr) = word (observe A d) v l := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, word, ih]; rfl
  rw [← e,hy]

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [FiniteDimensional ℝ X] [Measure.IsOpenPosMeasure (volume : Measure X)]

theorem Weak.reconstruct (h : Sector F A v d adj) (k : Sector G B w d adj)
    (hd : ∀ i, D ∈ 𝓝 (d i)) (hab : a < b)
    (e : Weak (Ioo a b ×ˢ D) (functional F A v) (functional G B w)) :
    ∃! U, Dictionary (alphabet F A d) (alphabet G B d) v w U :=
  of_responses h.total k.total h.all_paired k.all_paired
    (LocalAgreement.words h.continuous k.continuous h.spectral k.spectral h.fixed k.fixed
      hd hab e.complex)

theorem Weak.duality {adj : X → X} (h : Sector F A v id adj) (k : Sector G B w id adj)
    (hab : a < b)
    (e : Weak (Ioo a b ×ˢ univ) (functional F A v) (functional G B w)) :
    Duality v w (action F) (action G) (observe A id) (observe B id)
      (functional F A v) (functional G B w) := by
  obtain ⟨U,q,_⟩ := e.reconstruct h k (fun _ => univ_mem) hab
  have t : ∀ s x, U (F.U s x) = G.U s (U x) := fun s => q.2 (.inl s)
  have m : ∀ i x, U (A i x) = B i (U x) := fun i => q.2 (.inr i)
  refine ⟨U,q.1,t,m,fun J => ?_⟩
  exact (functional_map J h.continuous k.continuous U t m v).trans (by rw [q.1])

theorem source_iff {adj : X → X} (h : Sector F A v id adj) (k : Sector G B w id adj)
    (hab : a < b) :
    Weak (Ioo a b ×ˢ univ) (functional F A v) (functional G B w) ↔
    Duality v w (action F) (action G) (observe A id) (observe B id)
      (functional F A v) (functional G B w) := by
  refine ⟨fun e => e.duality h k hab, ?_⟩
  rintro ⟨_,_,_,_,e⟩ g hg hk _
  exact (Eventually.of_forall fun _ => e _).frequently

end
end Theory.SpatialSource
