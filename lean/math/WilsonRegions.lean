import math.WilsonPackets
import math.WilsonWalls

/-!
# Variance recovered in the interior of a region

First predict the signal from all variables in S. Remove the part
predicted from the boundary S ∖ A. Locality makes this difference
orthogonal to all observables outside A.
-/

set_option autoImplicit false

namespace Theory.WilsonResampling
noncomputable section
open Real Filter Topology Set MeasureTheory WilsonChebyshev
open scoped Classical

variable {I G : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure (I → G)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : C(I → G,ℝ)} (p : ∀ x, 0 < D x)


variable {A S : Set I}

def extra (A S : Set I) (f : C(I → G,ℝ)) :=
  let R := resample μ D p
  R Sᶜ f - R (Sᶜ ∪ A) f

def gain (A S : Set I) (f : C(I → G,ℝ)) :=
  blockLoss μ D p Sᶜ (Sᶜ ∪ A) f

theorem gain_pair (A S : Set I) (f : C(I → G,ℝ)) :
    let V := covariance μ D p
    let g := extra μ p A S f
    V.pair f g = gain μ p A S f ∧ V.pair g g = gain μ p A S f := by
  have h := (orthogonal μ D p Sᶜ).2 f
  have j := (orthogonal μ D p (Sᶜ ∪ A)).2 f
  dsimp only [extra,gain]
  constructor
  · rw [blockLoss_eq μ D p (subset_union_left (s:=Sᶜ) (t:=A)),map_sub,h,j]
  · dsimp only [blockLoss]
    rw [resample_nested μ D p (show Sᶜ ⊆ Sᶜ ∪ A from subset_union_left)]

omit [μ.IsMulLeftInvariant] in
theorem extra_uses (A S : Set I) (f : C(I → G,ℝ)) :
    Uses S (extra μ p A S f) := by
  have a := resample_outside μ D p Sᶜ f
  have b := resample_outside μ D p (Sᶜ ∪ A) f
  rw [compl_compl] at a
  intro x y v
  exact congrArg₂ (· - ·) (a x y v) (b x y (v.mono (fun i h => by
    by_contra q
    exact h (Or.inl q))))

theorem extra_zero (h : LocalRatio D A S) (f : C(I → G,ℝ)) :
    resample μ D p A (extra μ p A S f) = 0 := by
  have b := resample_outside μ D p Sᶜ f
  rw [compl_compl] at b
  have c := restrict_update μ D p (show A ⊆ Sᶜ ∪ A from subset_union_right)
    (fun i q => q.2.resolve_left (fun a => a q.1)) Subset.rfl h b
  rw [resample_nested μ D p subset_union_left] at c
  unfold extra
  dsimp only
  rw [map_sub,← c,resample_fixed μ D p A
    ((resample_outside μ D p (Sᶜ ∪ A) f).mono (compl_subset_compl.mpr subset_union_right)),sub_self]

/-- A lattice translation or any measure-preserving relabelling. -/
structure Relabel (μ : Measure (I → G)) (D : C(I → G,ℝ)) where
  σ : I ≃ I
  T : C(I → G,I → G)
  apply : ∀ x i, T x i = x (σ i)
  prior : MeasurePreserving T μ μ
  weight : ∀ x, D (T x) = D x

variable {μ}

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem Relabel.pair (u : Relabel μ D) (f g : C(I → G,ℝ)) :
    (covariance μ D p).pair (f.comp u.T) (g.comp u.T) = (covariance μ D p).pair f g := by
  have h := tilt_invariant μ D u.T u.prior u.weight
  change mean μ D (f.comp u.T * g.comp u.T) -
    mean μ D (f.comp u.T) * mean μ D (g.comp u.T) = mean μ D (f*g) - mean μ D f * mean μ D g
  rw [show f.comp u.T * g.comp u.T = (f*g).comp u.T from rfl,h,h,h]

theorem extra_orthogonal (h : LocalRatio D A S) (f : C(I → G,ℝ)) (u v : Relabel μ D)
    (d : Disjoint (u.σ '' A) (v.σ '' S)) :
    let g := extra μ p A S f
    (covariance μ D p).pair (g.comp u.T) (g.comp v.T) = 0 := by
  intro g
  have a : Uses (u.σ '' A)ᶜ (g.comp v.T) := by
    intro x y b
    apply extra_uses μ p A S f
    intro i e
    rw [v.apply,v.apply]
    exact b (fun z => Set.disjoint_left.mp d z (mem_image_of_mem _ e))
  have j : resample μ D p (u.σ '' A) (g.comp u.T) = 0 := by
    rw [resample_change μ D p u.σ u.T u.apply u.prior u.weight,
      Set.preimage_image_eq _ u.σ.injective,extra_zero μ p h]
    rfl
  rw [← pair_preserved μ D p _ _ a,j,map_zero,LinearMap.zero_apply]


/-- No assumption on the number of links in the region or on the
degree of the observable. Only the interior must miss each of the
other translated regions. -/
theorem region_bound (h : LocalRatio D A S) (f : C(I → G,ℝ)) (u : ℕ → Relabel μ D)
    (s : Finset ℕ) (K : ℕ) (l : ∀ i ∈ s, i ≤ K)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint ((u i).σ '' A) ((u j).σ '' S))
    {a : ℝ}
    (q : ∀ i, let z := f.comp (u (i+1)).T - f.comp (u i).T
              (covariance μ D p).pair z z ≤ a) :
    (s.card:ℝ)*gain μ p A S f ≤ 2*(covariance μ D p).pair f f + 2*s.card*(K:ℝ)^2*a := by
  let x i := f.comp (u i).T
  let g i := (extra μ p A S f).comp (u i).T
  have b := gain_pair μ p A S f
  have v := (covariance μ D p).packet_cost (f:=x) (g:=g) s K q l
    (fun i _ => ((u i).pair p _ _).trans b.1) (fun i _ => ((u i).pair p _ _).trans b.2)
    (fun i e j k n => extra_orthogonal p h f _ _ (d i e j k n))
  unfold x at v
  rwa [(u 0).pair p] at v



def wallGain (H A S : Set I) (f : C(I → G,ℂ)) :=
  gain μ p A S (resample μ D p H (realPart f)) +
  gain μ p A S (resample μ D p H (imagPart f))

omit [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
theorem wallGain_nonneg (H A S : Set I) (f : C(I → G,ℂ)) :
    0 ≤ wallGain (μ:=μ) p H A S f :=
  add_nonneg ((covariance μ D p).nonneg _) ((covariance μ D p).nonneg _)

theorem wallGain_bound (h : LocalRatio D A S) (H : Set I) (f : C(I → G,ℂ))
    (u : ℕ → Relabel μ D) (s : Finset ℕ) (K : ℕ) (l : ∀ i ∈ s, i ≤ K)
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint ((u i).σ '' A) ((u j).σ '' S))
    (v : ∀ i, (u i).σ ⁻¹' H = H)
    (b : ∀ i x, (u (i+1)).T x = (u 1).T ((u i).T x)) :
    (s.card:ℝ)*wallGain (μ:=μ) p H A S f ≤ 2*wallVariance μ D p H f +
      2*s.card*(K:ℝ)^2*wallVariance μ D p H (f.comp (u 1).T - f) := by
  let R := resample μ D p H
  let V := covariance μ D p
  have z (g : C(I → G,ℝ)) :
      s.card*gain μ p A S (R g) ≤ 2*V.pair (R g) (R g) +
        2*s.card*(K:ℝ)^2*V.pair (R (g.comp (u 1).T - g)) (R (g.comp (u 1).T - g)) := by
    apply region_bound p h (R g) u s K l d
    intro i
    have r : R (g.comp (u 1).T) = (R g).comp (u 1).T := by
      unfold R
      rw [resample_change μ D p _ _ (u 1).apply (u 1).prior (u 1).weight,v]
    have e : (R g).comp (u (i+1)).T - (R g).comp (u i).T =
        (R (g.comp (u 1).T - g)).comp (u i).T := by
      rw [map_sub,r]
      ext x
      simp only [ContinuousMap.comp_apply,ContinuousMap.sub_apply,b i]
    dsimp only
    rw [e]
    exact ((u i).pair p _ _).le
  rw [wallGain,wallVariance,wallVariance]
  change s.card * (gain μ p A S (R (realPart f)) + gain μ p A S (R (imagPart f))) ≤
    2*(V.pair (R (realPart f)) (R (realPart f)) + V.pair (R (imagPart f)) (R (imagPart f))) +
    2*s.card*(K:ℝ)^2 * _
  have e := add_le_add (z (realPart f)) (z (imagPart f))
  rw [mul_add, mul_add (2:ℝ), mul_add (2 * s.card * (K:ℝ)^2),add_add_add_comm]
  exact e


end
end Theory.WilsonResampling
