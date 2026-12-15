import FromAxioms.PhysicalInputs
import FromAxioms.Shannon

/-!
# The static entropy rule from competing replica actions

Put u = n - 1. For a finite density matrix the derivative of minus the log
replica trace at zero is the von Neumann entropy, including zero eigenvalues.
The semiclassical inputs are a dominant saddle for real n just above one
and the conical action up to a uniform error of order little-o of u.
Minimization and differentiation are not interchanged. The minimizing saddle
may change as n varies.
-/

namespace FromAxioms.ReplicaLength
open scoped ComplexOrder
open Real Filter Topology Shannon Matrix Holography PhysicalInputs
noncomputable section
variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {G : ℝ}

def cost (p : ι → ℝ) (u : ℝ) := -log (∑ i, p i ^ (1 + u))

private theorem power {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun u : ℝ => a ^ (1 + u)) (a * log a) 0 := by
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [zero_mul]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with u hu
    exact zero_rpow (by linarith)
  · simpa [mul_comm] using HasDerivAt.const_rpow h ((hasDerivAt_id' (0:ℝ)).const_add 1)

theorem replica_deriv (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    HasDerivAt (cost p) (shannon 1 p) 0 := by
  have hs : HasDerivAt (fun u : ℝ => ∑ i, p i ^ (1 + u)) (∑ i, p i * log (p i)) 0 :=
    HasDerivAt.fun_sum fun i _ => power (hp i)
  exact (hs.log (by simp [hn])).neg.congr_deriv (by simp [shannon, hn])

/-- n copies of a cone with deficit 2π(1-1/n), weighted by length/(8πG). -/
def cone (G u l : ℝ) :=
  (1 + u) * (2 * π * (1 - 1 / (1 + u))) * l / (8 * π * G)

theorem cone_eq (hg : 0 < G) {u : ℝ} (hu : 0 < u) (l : ℝ) :
    cone G u l = u * (l / (4 * G)) := by
  unfold cone
  have := pi_pos
  field_simp
  ring

/-- A saddle is labelled by a curve, with a supplied length functional.
The error bound holds uniformly over the competing curves. -/
def Replicas {C : Type*} (p : ι → ℝ) (len : C → ℝ) (G : ℝ) : Prop :=
  ∃ (I : ℝ → C → ℝ) (err : ℝ → ℝ), err 0 = 0 ∧ HasDerivAt err 0 0 ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), IsLeast (Set.range (I u)) (cost p u) ∧
      ∀ c, |I u c - cone G u (len c)| ≤ err u

theorem minimal {C : Type*} {len : C → ℝ} {l : ℝ} (hg : 0 < G)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (rep : Replicas p len G)
    (shortest : IsLeast (Set.range len) l) :
    shannon 1 p = l / (4 * G) := by
  obtain ⟨I,err,h₀,he,hs⟩ := rep
  have hf := (replica_deriv hp hn).tendsto_slope_zero_right
  have hε := he.tendsto_slope_zero_right
  have hz : cost p 0 = 0 := by simp [cost, hn]
  simp only [zero_add, hz, h₀, sub_zero, smul_eq_mul] at hf hε
  have lo := hε.const_sub (l / (4 * G))
  have hi := hε.const_add (l / (4 * G))
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_nhds_unique hf (lo.squeeze' hi ?_ ?_)
  · filter_upwards [hs, self_mem_nhdsWithin] with u h hu
    have hpos : 0 < u := hu
    obtain ⟨c,hc⟩ := h.1.1
    have he' := (abs_le.mp (h.2 c)).1
    rw [cone_eq hg hpos, hc] at he'
    have hb := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (shortest.2 (Set.mem_range_self c))
        (show 0 ≤ 4 * G by positivity)) hpos.le
    have hd := mul_le_mul_of_nonneg_left (show u * (l / (4 * G)) - err u ≤ cost p u
      by linarith) (inv_nonneg.mpr hpos.le)
    rwa [mul_sub, inv_mul_cancel_left₀ hpos.ne'] at hd
  · filter_upwards [hs, self_mem_nhdsWithin] with u h hu
    have hpos : 0 < u := hu
    obtain ⟨c,hc⟩ := shortest.1
    have he' := (abs_le.mp (h.2 c)).2
    rw [cone_eq hg hpos, hc] at he'
    have hb := h.1.2 (Set.mem_range_self c)
    have hd := mul_le_mul_of_nonneg_left (show cost p u ≤ u * (l / (4 * G)) + err u
      by linarith) (inv_nonneg.mpr hpos.le)
    rwa [mul_add, inv_mul_cancel_left₀ hpos.ne'] at hd

variable [DecidableEq ι]

theorem quantum {C : Type*} {len : C → ℝ} {l : ℝ} (hg : 0 < G)
    {ρ : Matrix ι ι ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (rep : Replicas hp.isHermitian.eigenvalues len G)
    (shortest : IsLeast (Set.range len) l) : vonNeumann 1 ρ = l / (4 * G) := by
  rw [vonNeumann_eq_shannon 1 hp]
  refine minimal hg hp.eigenvalues_nonneg ?_ rep shortest
  have h := congrArg Complex.re (hp.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
  simpa [Complex.re_sum] using h


/-- Include the regulated semicircle and all regular upper half-plane
competitors between its endpoints. -/
def lengths (L ℓ ε : ℝ) : Set ℝ :=
  let t := arcsin (2 * ε / ℓ)
  let r := ℓ / 2
  {l | l = surfaceLength L ℓ ε ∨
    ∃ (x z dx dz : ℝ → ℝ) (a b : ℝ), a ≤ b ∧
      ContinuousOn x (Set.Icc a b) ∧ ContinuousOn z (Set.Icc a b) ∧
      (∀ s ∈ Set.Ioo a b, HasDerivAt x (dx s) s) ∧
      (∀ s ∈ Set.Ioo a b, HasDerivAt z (dz s) s) ∧
      (∀ s ∈ Set.Icc a b, 0 < z s) ∧
      MeasureTheory.IntegrableOn (fun s => √(dx s ^ 2 + dz s ^ 2) / z s) (Set.Icc a b) ∧
      x a = r * cos t ∧ z a = r * sin t ∧
      x b = r * cos (π - t) ∧ z b = r * sin (π - t) ∧
      l = hypLength L dx dz z a b}

theorem interval {ρ : Matrix ι ι ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {L ℓ ε : ℝ} (hg : 0 < G) (hl : 0 ≤ L) (he : 0 < ε) (hw : 2 * ε < ℓ)
    (rep : Replicas hp.isHermitian.eigenvalues (fun l : lengths L ℓ ε => l.val) G) :
    IntervalRule (vonNeumann 1 ρ) L G ℓ ε := by
  apply quantum hg hp ht rep
  refine ⟨⟨⟨_, Or.inl rfl⟩,rfl⟩, ?_⟩
  rintro _ ⟨⟨l,h⟩,rfl⟩
  rcases h with rfl | ⟨x,z,dx,dz,a,b,hab,hx,hz,hxd,hzd,hpos,hint,xa,za,xb,zb,rfl⟩
  · exact le_rfl
  obtain ⟨h₀,h₁,_⟩ := cutoff_angle ℓ ε he hw
  exact semicircle_is_shortest L 0 (ℓ/2) (arcsin (2 * ε / ℓ)) (π - arcsin (2 * ε / ℓ))
    hl (by linarith) h₀ (by linarith) (by linarith) x z dx dz a b hab hx hz hxd hzd
    hpos hint (by simpa only [zero_add] using xa) za (by simpa only [zero_add] using xb) zb

end
end FromAxioms.ReplicaLength
