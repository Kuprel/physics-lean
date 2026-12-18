import math.HyperbolicOrthant
import math.HyperbolicEstimate

/-!
# Improving accuracy and controlling every spatial derivative
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

def mesh (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

theorem mesh_pos (m) : 0 < mesh m := by unfold mesh; positivity

theorem mesh_le (m) : mesh m ≤ 1 :=
  (div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr (by simp)

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι}
  {f : Vector ι} {a : ℝ}

structure Refinement (K : Set Space) (a : ℝ) (A : Coeff ι) (f : Vector ι) where
  u : ℕ → Vector ι
  r : ℕ → Vector ι
  trial : ∀ m, Trial K a (mesh m) A f (u m) (r m)
  small : ∀ (m : ℕ) t, |t-a| ≤ m → Cap m (r m) t (mesh m)

def refineMesh (ha : A.In K) (hf : ∀ i, Localized K (f i))
    (hk : IsCompact K) (a) : Refinement K a A f := by
  choose u r e d using fun m =>
    approximate ha hf hk (mesh_pos m) a (m:ℝ) m (mesh_pos m)
  exact ⟨u,r,e,d⟩

namespace Refinement
variable (V : Refinement K a A f)

theorem residual (n : ℕ) (R : ℝ) :
    ∀ᶠ m in atTop, ∀ t, |t-a| ≤ R → Cap n (V.r m) t (mesh m) := by
  filter_upwards [eventually_ge_atTop n,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop R)] with m hm hmr t ht i w hw x
  exact V.small m t (ht.trans hmr) i w (hw.trans hm) x

theorem jets (ha : A.In K) (hf : ∀ i, Localized K (f i))
    (hk : IsCompact K) (n : ℕ) (R : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ t, |t-a| ≤ R → Cap n (V.u m) t D := by
  obtain ⟨B,b,hb⟩ := cap (n+3) hf hk a R
  obtain ⟨M,l,h⟩ := uniform_energy ha hk a R (n+3)
  have hvol : 0 ≤ volume.real K := measureReal_nonneg
  refine ⟨(volume.real K + M)*(B+1),by positivity,?_⟩
  filter_upwards [V.residual (n+3) R] with m hm t ht
  have hr (s) (hs : |s-a| ≤ R) : Cap (n+3) (f - V.r m) s (B+1) := by
    intro i w hw x
    rw [Pi.sub_apply,jet_sub (hf i).smooth ((V.trial m).error i).smooth,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hb s hs i w hw x)
      ((hm s hs i w hw x).trans (mesh_le _)))
  exact uniform_points hk (V.trial m).loc (by positivity)
    (h (V.trial m) (mesh_pos m) hf hr t ht)

end Refinement

theorem delta_mean {g : Scalar} (hg : ContDiff ℝ ∞ g)
    (k : Index) (p : Event) {h : ℝ} (hh : 0 < h) :
    ∃ s : ℝ, |s| ≤ h ∧ delta h k g p = dir (axis k) g (p + s • axis k) := by
  have d := move_derivative hg p k
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ (neg_lt_self hh)
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
  rw [show h- -h = 2*h by ring] at he
  exact ⟨s,(abs_lt.mpr hs).le,he.symm⟩


omit [Fintype ι] in
theorem Terms.uniform {P : Expression ι} {n : ℕ} (hp : Terms K n 1 P)
    (hk : IsCompact K) (a R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → ∀ u : Profile ι, ∀ t B, |t-a| ≤ R →
      Cap (n+1) u.val t B → ∀ x, |P h u (t,x)| ≤ C*B := by
  induction hp with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | atom hc b j w hw ho =>
    obtain ⟨C,c,hc'⟩ := hc.bound hk a R
    refine ⟨C,c,fun h hh u t B ht hu x => ?_⟩
    simp only [Pi.mul_apply,abs_mul]
    refine mul_le_mul (hc' (t,x) ht) ?_ (abs_nonneg _) c
    cases b with
    | none => exact hu j w (hw.trans (Nat.le_succ _)) _
    | some k =>
      obtain ⟨s,_,e⟩ := delta_mean (smooth_jet (u.property j) w) k (t,x) hh
      rw [step,e]
      simpa [axis] using hu j (k::w) ho (x + s • Pi.single k (1:ℝ))
  | add _ _ ep eq =>
    obtain ⟨C,c,hc⟩ := ep
    obtain ⟨D,d,hd⟩ := eq
    refine ⟨C+D,add_nonneg c d,fun h hh u t B ht hu x => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hc h hh u t B ht hu x) (hd h hh u t B ht hu x))

namespace Refinement
variable (V : Refinement K a A f)

def profile (m : ℕ) : Profile ι := ⟨V.u m,fun i => ((V.trial m).loc i).smooth⟩

theorem time_eq (ha : A.In K) (hf : ∀ i, Localized K (f i)) (m i w) :
    dir T (jet w (V.u m i)) = jet w (stencil A (mesh m) (V.u m) i)
      + jet w (f i) - jet w (V.r m i) := by
  have hs := (ha.stencil (fun j => ((V.trial m).loc j).smooth) (mesh m) i).smooth
  rw [← jet_dir ((V.trial m).loc i).smooth]
  rw [(V.trial m).rate,jet_sub (f:=stencil A (mesh m) (V.u m) i+f i) (hs.add (hf i).smooth) ((V.trial m).error i).smooth,
    jet_add hs (hf i).smooth]

theorem time_bound (ha : A.In K) (hf : ∀ i, Localized K (f i))
    (hk : IsCompact K) (w : Word) (i) (R : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ p : Event, |p.1-a| ≤ R →
      |dir T (jet w (V.u m i)) p| ≤ D := by
  obtain ⟨B,b,hb⟩ := (hf i).jets hk w |>.bound hk a R
  obtain ⟨C,c,hc⟩ := V.jets ha hf hk (w.length+1) R
  obtain ⟨D,d,hd⟩ := (differentiated ha hk w i).uniform hk a R
  refine ⟨D*C+B+1,by positivity,?_⟩
  filter_upwards [hc,V.residual w.length R] with m he hr p hp
  rw [V.time_eq ha hf,Pi.sub_apply,Pi.add_apply]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (hd _ (mesh_pos m) (V.profile m) p.1 _ hp (he _ hp) p.2) (hb p hp)))
    ((hr p.1 hp i w le_rfl p.2).trans (mesh_le _)))

end Refinement

end
end Theory.Hyperbolic
