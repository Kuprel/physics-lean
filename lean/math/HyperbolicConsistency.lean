import math.HyperbolicCompactness

/-!
# Consistency of the difference operator and its spatial derivatives
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace Joint
variable {u v : ℕ → Scalar} {s g : Scalar}

theorem add (h : Joint u s) (k : Joint v g) : Joint (fun n => u n + v n) (s+g) :=
  fun p => (h p).add (k p)

theorem sub (h : Joint u s) (k : Joint v g) : Joint (fun n => u n - v n) (s-g) :=
  fun p => (h p).sub (k p)

theorem mul (h : Joint u s) (k : Joint v g) : Joint (fun n => u n * v n) (s*g) :=
  fun p => (h p).mul (k p)

theorem const (h : Continuous s) : Joint (fun _ => s) s :=
  fun p => (h.tendsto p).comp tendsto_snd

theorem sum {ι : Type} (a : Finset ι) {F : ℕ → ι → Scalar} {G : ι → Scalar}
    (h : ∀ i, Joint (fun n => F n i) (G i)) :
    Joint (fun n => ∑ i ∈ a, F n i) (∑ i ∈ a, G i) := by
  intro p
  simp only [Finset.sum_apply]
  exact tendsto_finsetSum _ fun i _ => h i p

theorem difference {k : Index} (h : Joint (fun m => dir (axis k) (u m)) s)
    (hu : ∀ m, ContDiff ℝ ∞ (u m)) :
    Joint (fun m => delta (mesh m) k (u m)) s := by
  choose b hb he using fun (y : ℕ × Event) => delta_mean (hu y.1) k y.2 (mesh_pos y.1)
  intro p
  have l : Tendsto b (tails ×ˢ 𝓝 p) (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((mesh_tendsto.mono_left tails_le).comp tendsto_fst)
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hb))
  have q : Tendsto (fun y => y.2 + b y • axis k) (tails ×ˢ 𝓝 p) (𝓝 p) := by
    simpa using (tendsto_snd (f:=tails) (g:=𝓝 p)).add (l.smul_const (axis k))
  exact ((h p).comp (tendsto_fst.prodMk q)).congr' (Eventually.of_forall fun y => (he y).symm)

end Joint

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι}
  {f : Vector ι} {a : ℝ} {V : Refinement K a A f}

theorem Terms.limit {P : Expression ι} {n r : ℕ} (hp : Terms K n r P)
    (ha : A.In K) (hf : ∀ i, Localized K (f i)) (hk : IsCompact K)
    {d : ℕ} (hs : ∀ w i, ContDiff ℝ d (V.limit w i)) :
    ∃ g, Joint (fun m => P (mesh m) (V.profile m)) g ∧ ContDiff ℝ d g := by
  induction hp with
  | zero => exact ⟨0,Joint.const continuous_const,contDiff_const⟩
  | atom hc b j w _ _ =>
    have l (v) := V.converges ha hf hk v j
    have e : ContDiff ℝ d _ := hc.smooth.of_le (WithTop.coe_le_coe.mpr (show (d : ℕ∞) ≤ ⊤ from le_top))
    cases b with
    | none => exact ⟨_,(Joint.const hc.smooth.continuous).mul (l w),e.mul (hs w j)⟩
    | some k =>
      have h : Joint (fun m => delta (mesh m) k (jet w (V.u m j))) (V.limit (k::w) j) :=
        (l (k::w)).difference (fun m => smooth_jet ((V.trial m).loc j).smooth w)
      exact ⟨_,(Joint.const hc.smooth.continuous).mul h,e.mul (hs (k::w) j)⟩
  | add _ _ ep eq =>
    obtain ⟨p,lp,sp⟩ := ep
    obtain ⟨q,lq,sq⟩ := eq
    exact ⟨p+q,lp.add lq,sp.add sq⟩

theorem Joint.differential {u : ℕ → Scalar} {g v : Scalar} {z : Index → Scalar}
    (hu : ∀ m, ContDiff ℝ ∞ (u m)) (h : Joint u g)
    (ht : Joint (fun m => dir T (u m)) v)
    (hx : ∀ i, Joint (fun m => dir (axis i) (u m)) (z i)) (p : Event) :
    HasFDerivAt g (assemble (v p) (fun i => z i p)) p := by
  let D : Event → Dual := fun x => assemble (v x) (fun i => z i x)
  have e : Joint (fun m => fderiv ℝ (u m)) D := by
    intro q
    have l : Tendsto (fun y : ℕ × Event =>
        assemble (dir T (u y.1) y.2) (fun i => dir (axis i) (u y.1) y.2))
        (tails ×ˢ 𝓝 q) (𝓝 (D q)) :=
      ((ht q).smul_const timeForm).add
        (tendsto_finsetSum _ fun i _ => (hx i q).smul_const (spaceForm i))
    simpa only [dir,components] using l
  exact hasFDerivAt_of_tendstoUniformlyOnFilter (e.uniform p)
    (Eventually.of_forall fun y => ((hu y.1).differentiable (by simp) _).hasFDerivAt)
    (Eventually.of_forall h.point)

theorem Refinement.smooth_limit (V : Refinement K a A f)
    (ha : A.In K) (hf : ∀ i, Localized K (f i)) (hk : IsCompact K) (w i) :
    ContDiff ℝ ∞ (V.limit w i) := by
  rw [contDiff_infty]
  intro d
  induction d generalizing w i with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (V.converges ha hf hk w i).continuous
  | succ d ih =>
    obtain ⟨r,l,s⟩ := (differentiated ha hk w i).limit ha hf hk ih
    have ht : Joint (fun m => dir T (jet w (V.u m i))) (r + jet w (f i) - 0) := by
      simp_rw [V.time_eq ha hf]
      exact (l.add (Joint.const (smooth_jet (hf i).smooth w).continuous)).sub (V.vanishes w i)
    let z := fun k => V.limit (k::w) i
    have D := Joint.differential (z:=z)
      (fun m => smooth_jet ((V.trial m).loc i).smooth w)
      (V.converges ha hf hk w i) ht (fun k => V.converges ha hf hk (k::w) i)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (D p).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ _ = _ from funext fun p => (D p).fderiv]
    have h' : ContDiff ℝ d (r + jet w (f i) - 0) := by
      rw [sub_zero]
      exact s.add (contDiff_infty.mp (smooth_jet (hf i).smooth w) d)
    exact (h'.smul contDiff_const).add
      (ContDiff.sum fun k _ => (ih (k::w) i).smul contDiff_const)

end
end Theory.Hyperbolic
