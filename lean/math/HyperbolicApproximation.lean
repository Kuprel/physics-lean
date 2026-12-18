import math.HyperbolicIteration

/-!
# Approximate solutions by successively integrating the residual

For each positive mesh and each prescribed finite order, a finite
iteration suffices. No existence theorem for a differential equation
with values in a Fréchet space is required.
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {ι : Type} [Fintype ι] {K : Set Space} {A : Coeff ι}
  {f : Vector ι} {a R h : ℝ}

structure Trial (K : Set Space) (a h : ℝ) (A : Coeff ι) (f u r : Vector ι) : Prop where
  loc : ∀ i, Localized K (u i)
  error : ∀ i, Localized K (r i)
  data : ∀ i x, u i (a,x) = 0
  rate : ∀ i, dir T (u i) = stencil A h u i + f i - r i

theorem Trial.improve {u r : Vector ι} (tr : Trial K a h A f u r) (ha : A.In K) :
    Trial K a h A f (u + fun i => primitive a (r i))
      (stencil A h (fun i => primitive a (r i))) := by
  let v := fun i => primitive a (r i)
  have hv (i) : Localized K (v i) := (tr.error i).integrate a
  refine ⟨fun i => (tr.loc i).add (hv i),ha.stencil (fun i => (hv i).smooth) h,
    fun i x => by simp [primitive,tr.data],fun i => ?_⟩
  have e : stencil A h (u + v) - stencil A h v = stencil A h u := by
    rw [← stencil_sub,add_sub_cancel_right]
  change dir T (u i + v i) = stencil A h (u+v) i + f i - stencil A h v i
  rw [dir_add (tr.loc i).smooth (hv i).smooth,tr.rate,
    show dir T (v i) = r i from rate_primitive (tr.error i).smooth a,← e,Pi.sub_apply]
  abel

omit [Fintype ι] in
theorem improve_cap {r : Vector ι} (hr : ∀ i, Localized K (r i))
    (n : ℕ) {B L : ℝ} (hb : 0 ≤ B) (e : ∀ t, |t-a| ≤ R →
      Cap n r t (B * exp (L * |t-a|) * L)) (t) (ht : |t-a| ≤ R) :
    Cap n (fun i => primitive a (r i)) t (B * exp (L * |t-a|)) := by
  intro i w hw x
  have hf := (hr i).smooth
  have hp := smooth_primitive hf a
  have d (s) := time_derivative (smooth_jet hp w) x s
  rw [← jet_dir hp,rate_primitive hf a] at d
  exact exponential_barrier hb d (zero_jets hp (fun y => by simp [primitive]) w x)
    (fun s hs => e s (hs.trans ht) i w hw x)

theorem approximate (ha : A.In K) (hf : ∀ i, Localized K (f i))
    (hk : IsCompact K) (hh : 0 < h) (a R : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ u r, Trial K a h A f u r ∧ ∀ t, |t-a| ≤ R → Cap n r t ε := by
  obtain ⟨D,hd,d⟩ := fixed_stencil ha hk hh n a R
  obtain ⟨C,hc,c⟩ := cap n hf hk a R
  let L := 2*D+1
  have l : 1 ≤ L := by unfold L; linarith
  have hl : 0 < L := zero_lt_one.trans_le l
  have go (m : ℕ) : ∃ u r, Trial K a h A f u r ∧
      ∀ t, |t-a| ≤ R → Cap n r t (C*(1/2)^m * exp (L*|t-a|) * L) := by
    induction m with
    | zero =>
      refine ⟨0,f,⟨fun _ => Localized.zero,hf,fun _ _ => rfl,fun i => ?_⟩,
        fun t ht i w hw x => (c t ht i w hw x).trans ?_⟩
      · simp [dir_null]
      · rw [pow_zero,mul_one]
        exact (le_mul_of_one_le_right hc (Real.one_le_exp_iff.mpr (by positivity))).trans
          (le_mul_of_one_le_right (by positivity) l)
    | succ m ih =>
      obtain ⟨u,r,tr,err⟩ := ih
      refine ⟨_,_,tr.improve ha,fun t ht i w hw x => ?_⟩
      have b : 0 ≤ C*(1/2:ℝ)^m := by positivity
      have eq := d _ (fun j => smooth_primitive (tr.error j).smooth a) t _ ht
        (mul_nonneg b (exp_pos _).le) (improve_cap tr.error n b err t ht) i w hw x
      refine eq.trans ?_
      rw [pow_succ]
      calc
        _ ≤ L/2 * (C*(1/2:ℝ)^m*exp (L*|t-a|)) :=
          mul_le_mul_of_nonneg_right (by unfold L; linarith) (by positivity)
        _ = _ := by ring
  have lim : Tendsto (fun m : ℕ => C*(1/2:ℝ)^m * exp (L*R) * L) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul C).mul_const
      (exp (L*R))).mul_const L
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨u,r,tr,err⟩ := go m
  refine ⟨u,r,tr,fun t ht i w hw x => (err t ht i w hw x).trans
    (le_trans ?_ (le_of_lt hm))⟩
  gcongr

end
end Theory.Hyperbolic
