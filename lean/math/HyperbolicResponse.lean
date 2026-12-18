import math.HyperbolicChart

/-!
# A pointwise stability bound for the exact evolution with zero data
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι}

/-- One constant works for arbitrary smooth sources on the slab.
The norm uses three spatial derivatives, no time derivatives. -/
theorem stable_zero (ha : A.In K) (hk : IsCompact K) (a R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f : Vector ι} {B : ℝ}, 0 ≤ B →
      (∀ i, Localized K (f i)) → (∀ t, |t-a| ≤ R → Cap 3 f t B) →
      ∃ u, (∀ i, Localized K (u i)) ∧ (∀ i x, u i (a,x) = 0) ∧ Evolves A f u ∧
        ∀ i (p : Event), |p.1-a| ≤ R → |u i p| ≤ M*B := by
  obtain ⟨M,l,h⟩ := uniform_energy ha hk a R 3
  have hvol : 0 ≤ volume.real K := measureReal_nonneg
  refine ⟨volume.real K + M,add_nonneg hvol l,fun {f B} b hf hb => ?_⟩
  let W := refineMesh ha hf hk a
  have lim (i p) : Tendsto (fun m => W.u m i p) tails (𝓝 (W.limit [] i p)) :=
    (W.converges ha hf hk [] i).point p
  refine ⟨W.limit [],fun i => ⟨W.smooth_limit ha hf hk [] i,fun p hp => ?_⟩,
    fun i x => ?_,W.equation ha hf hk,fun i p hp => ?_⟩
  · exact tendsto_nhds_unique (lim i p) (tendsto_const_nhds.congr fun m =>
      ((W.trial m).loc i).outside p hp |>.symm)
  · exact tendsto_nhds_unique (lim i (a,x)) (tendsto_const_nhds.congr fun m =>
      ((W.trial m).data i x).symm)
  have L : Tendsto (fun m => (volume.real K + M) * (B + mesh m)) tails
      (𝓝 ((volume.real K + M)*B)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=volume.real K + M)).mul
      ((tendsto_const_nhds (x:=B)).add (mesh_tendsto.mono_left tails_le))
  apply le_of_tendsto_of_tendsto (lim i p).abs L
  filter_upwards [(W.residual 3 R).filter_mono tails_le] with m hm
  have hr (t) (ht : |t-a| ≤ R) : Cap 3 (f - W.r m) t (B + mesh m) := by
    intro j w hw x
    rw [Pi.sub_apply,jet_sub (hf j).smooth ((W.trial m).error j).smooth,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hb t ht j w hw x) (hm t ht j w hw x))
  exact uniform_points (n:=0) hk (W.trial m).loc (add_pos_of_nonneg_of_pos b (mesh_pos m))
    (h (W.trial m) (mesh_pos m) hf hr p.1 hp) i [] le_rfl p.2


variable {D : Set Event} {c : Speed}

/-- Compare fields on compact causal domains. Only the cutoff of the
source is estimated. No estimates are needed on the two fields, or on
their spatial derivatives at the observation point. -/
theorem local_stability (ha : Smooth A) (hc : ∀ p ∈ D, CausalAt A c p)
    (a R : ℝ) (χ : Cutoff D univ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f u v : Vector ι} {B : ℝ}, 0 ≤ B →
      (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, ContDiff ℝ ∞ (u i)) →
      (∀ i, ContDiff ℝ ∞ (v i)) →
      (∀ t, |t-a| ≤ R → Cap 3 (fun i => χ.w * f i) t B) →
      (∀ p ∈ D, EvolvesAt A f u p) → (∀ p ∈ D, EvolvesAt A 0 v p) →
      (∀ p ∈ D, p.1 = a → ∀ i, u i p = v i p) →
      ∀ b ∈ D, |b.1-a| ≤ R → (b.1 ≠ a → Nonempty (Cut c a b D)) →
        ∀ i, |u i b - v i b| ≤ M*B := by
  have hχ : Localized (Prod.snd '' tsupport χ.w) χ.w :=
    ⟨χ.smooth,fun p hp => by_contra fun h => hp ⟨p,subset_tsupport _ h,rfl⟩⟩
  have hA := compact_coeff χ isOpen_univ
    (show SmoothOn A univ from fun b i j => (ha b i j).contDiffOn)
  obtain ⟨M,hM,H⟩ := stable_zero hA (χ.compact.isCompact.image continuous_snd) a R
  refine ⟨M,hM,fun {f u v B} hB hf hu hv h he hg h0 b hb hr hw i => ?_⟩
  by_cases ht : b.1 = a
  · rw [h0 b hb ht,sub_self,abs_zero]
    exact mul_nonneg hM hB
  obtain ⟨W⟩ := hw ht
  obtain ⟨z,hz,zero,eq,est⟩ := H hB (fun i => hχ.mul (hf i)) h
  have sz (i) := (hz i).smooth
  have hz' (p) (hp : p ∈ D) : EvolvesAt A f z p :=
    evolves_congr (B:=truncate χ A) (g:=fun j => χ.w * f j) (v:=z)
      (fun o i j => (truncate_agrees χ A hp o i j).symm)
      (fun _ => (χ.germ _ hp).eq_of_nhds.symm) (fun _ => EventuallyEq.rfl)
      (fun j => congrFun (eq j) p)
  have e (p) (hp : p ∈ D) : EvolvesAt A f (v+z) p := by
    intro j
    rw [Pi.add_apply,dir_add (hv j) (sz j),Pi.add_apply,hg p hp j,hz' p hp j,
      spatial_add A hv sz,Pi.add_apply,Pi.add_apply,Pi.zero_apply,Pi.zero_apply]
    abel
  have init (p) (hp : p ∈ D) (ht : p.1 = a) (j) : u j p = (v+z) j p := by
    have he' : z j p = 0 := by
      convert zero j p.2 using 2
      exact Prod.ext ht rfl
    rw [h0 p hp ht,Pi.add_apply,Pi.add_apply,he',add_zero]
  rw [W.compare (v:=v+z) ha hc hu (fun j => (hv j).add (sz j)) he e
    (fun _ _ _ => rfl) init i,Pi.add_apply,Pi.add_apply,add_sub_cancel_left]
  exact est i b hr


end
end Theory.Hyperbolic
