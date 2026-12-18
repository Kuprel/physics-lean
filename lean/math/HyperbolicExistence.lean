import math.HyperbolicConsistency

/-!
# Smooth solutions for compact spatial coefficients in a coordinate chart

No global bound in time and no positivity of the zeroth-order term is
required. No propagation or uniqueness theorem enters this construction.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι} {f : Vector ι} {a : ℝ}
  (V : Refinement K a A f)

namespace Refinement

theorem spatial_limit (ha : A.In K) (hf : ∀ i, Localized K (f i)) (hk : IsCompact K)
    (i : ι) (k : Index) :
    dir (axis k) (V.limit [] i) = V.limit [k] i := by
  have s (w j) : ContDiff ℝ (0:ℕ) (V.limit w j) := by
    rw [Nat.cast_zero,contDiff_zero]
    exact (V.converges ha hf hk w j).continuous
  obtain ⟨r,l,_⟩ := (differentiated ha hk [] i).limit ha hf hk s
  have ht : Joint (fun m => dir T (V.u m i)) (r + f i - 0) := by
    have he (m) : dir T (V.u m i) = stencil A (mesh m) (V.u m) i + f i - V.r m i :=
      (V.trial m).rate i
    simp_rw [he]
    exact (l.add (Joint.const (hf i).smooth.continuous)).sub (V.vanishes [] i)
  funext p
  have h := Joint.differential (z := fun j => V.limit [j] i)
    (fun m => ((V.trial m).loc i).smooth)
    (V.converges ha hf hk [] i) ht (fun j => V.converges ha hf hk [j] i) p
  rw [dir,h.fderiv,assemble_space]

theorem equation (ha : A.In K) (hf : ∀ i, Localized K (f i)) (hk : IsCompact K)
    (i : ι) : dir T (V.limit [] i) = spatial A (V.limit []) i + f i := by
  have op (b : Slot) (j) :
      Joint (fun m => step (mesh m) b (V.u m j)) (first b (V.limit [] j)) := by
    cases b with
    | none => exact V.converges ha hf hk [] j
    | some k =>
      rw [first,V.spatial_limit ha hf hk]
      exact (V.converges ha hf hk [k] j).difference (fun m => ((V.trial m).loc j).smooth)
  have hs : Joint (fun m => stencil A (mesh m) (V.u m) i) (spatial A (V.limit []) i) := by
    unfold stencil spatial action
    refine Joint.sum Finset.univ fun b => Joint.sum Finset.univ fun j => ?_
    exact (Joint.const (ha _ _ _).smooth.continuous).mul (op b j)
  have ht : Joint (fun m => dir T (V.u m i)) (spatial A (V.limit []) i + f i) := by
    have he (m) := (V.trial m).rate i
    simp_rw [he]
    simpa only [sub_zero,jet_nil] using
      (hs.add (Joint.const (hf i).smooth.continuous)).sub (V.vanishes [] i)
  funext p
  have h := Joint.differential (z := fun j => V.limit [j] i)
    (fun m => ((V.trial m).loc i).smooth)
    (V.converges ha hf hk [] i) ht (fun j => V.converges ha hf hk [j] i) p
  rw [dir,h.fderiv,assemble_time]

end Refinement

def Evolves (A : Coeff ι) (f u : Vector ι) :=
  ∀ i, dir T (u i) = spatial A u i + f i

theorem zero_data (ha : A.In K) (hf : ∀ i, Localized K (f i))
    (hk : IsCompact K) (a : ℝ) :
    ∃ u, (∀ i, Localized K (u i)) ∧ (∀ i x, u i (a,x) = 0) ∧ Evolves A f u := by
  let W := refineMesh ha hf hk a
  have lim (i p) : Tendsto (fun m => W.u m i p) tails (𝓝 (W.limit [] i p)) :=
    (W.converges ha hf hk [] i).point p
  refine ⟨W.limit [],fun i => ⟨W.smooth_limit ha hf hk [] i,fun p hp => ?_⟩,
    fun i x => ?_,W.equation ha hf hk⟩
  · exact tendsto_nhds_unique (lim i p) (tendsto_const_nhds.congr fun m =>
      ((W.trial m).loc i).outside p hp |>.symm)
  · exact tendsto_nhds_unique (lim i (a,x)) (tendsto_const_nhds.congr fun m =>
      ((W.trial m).data i x).symm)


variable {u v : Vector ι}

theorem smooth_first (b : Slot) {g : Scalar} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (first b g) := by
  cases b with
  | none => exact hg
  | some k => exact smooth_dir _ hg

theorem spatial_loc (ha : A.In K) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (i) :
    Localized K (spatial A u i) :=
  Localized.sum Finset.univ fun b => Localized.sum Finset.univ fun j =>
    (ha b i j).mul (smooth_first b (hu j))

theorem spatial_add (A : Coeff ι) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    spatial A (u+v) = spatial A u + spatial A v := by
  have h (b : Slot) (j) : first b (u j+v j) = first b (u j) + first b (v j) := by
    cases b with
    | none => rfl
    | some k => exact dir_add (hu j) (hv j) _
  funext i
  simp only [spatial,action,Pi.add_apply,h,mul_add,Finset.sum_add_distrib]

/-- The coefficients have common compact spatial support. The data and
source may be arbitrary smooth functions, with no growth condition. -/
theorem existence (ha : A.In K) (hk : IsCompact K) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (a : ℝ) {g : ι → Space → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ∃ u, (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ i x, u i (a,x) = g i x) ∧ Evolves A f u := by
  let G : Vector ι := fun i p => g i p.2
  have hG (i) : ContDiff ℝ ∞ (G i) := (hg i).comp contDiff_snd
  have z (i) : dir T (G i) = 0 := by
    funext ⟨t,x⟩
    exact (time_derivative (hG i) x t).unique (hasDerivAt_const t (g i x))
  let H : Vector ι := fun i => G i + primitive a (f i)
  have hs (i) : ContDiff ℝ ∞ (H i) := (hG i).add (smooth_primitive (hf i) a)
  obtain ⟨v,hv,h0,he⟩ := zero_data ha (spatial_loc ha hs) hk a
  refine ⟨v+H,fun i => (hv i).smooth.add (hs i),fun i x => ?_,fun i => ?_⟩
  · simp [H,G,primitive,h0]
  have d (i) : dir T (H i) = f i := by
    unfold H
    rw [dir_add (hG i) (smooth_primitive (hf i) a),z,zero_add,rate_primitive (hf i)]
  rw [Pi.add_apply,dir_add (hv i).smooth (hs i),d,he i,
    spatial_add A (fun j => (hv j).smooth) hs,Pi.add_apply]

end
end Theory.Hyperbolic
