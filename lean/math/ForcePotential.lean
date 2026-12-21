import math.ForceTauberian
import math.UnsolvedTargets

/-!
# A discrete potential criterion for the Wilson string target

Sum the limiting force at integer distances. For eventually decreasing
forces this discrete primitive carries exactly the information required
by the force asymptotics. No interchange of cutoff, volume, time or
distance limits is imposed by this criterion.
-/
namespace Theory.ForceTauberian
noncomputable section
set_option autoImplicit false
open Filter Set Topology UnsolvedTargets.Infrared

variable {F A : ℕ → ℝ} {σ c ε : ℝ}

def increment (A : ℕ → ℝ) (r : ℕ) := (r:ℝ)*(r+1:ℝ)*(A (r+1)-A r)

theorem tail (h : Tendsto (increment A) atTop (𝓝 0)) (p : 0 < ε) :
    ∀ᶠ r in atTop, ∀ s ≥ r, |A s-A r| ≤ ε/(r:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (Metric.ball_mem_nhds _ p))
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with r hr pr s hs
  have b : |A s-A r| ≤ ε/(r:ℝ) - ε/(s:ℝ) := by
    induction s, hs using Nat.le_induction with
    | base => simp
    | succ s hs ih =>
      have u := hn s (hr.trans hs)
      rw [Real.dist_eq,sub_zero,increment,abs_mul,
        abs_of_nonneg (show 0 ≤ (s:ℝ)*(s+1:ℝ) by positivity)] at u
      have sp : (0:ℝ) < s := Nat.cast_pos.mpr (pr.trans_le hs)
      have v : |A (s+1)-A s| ≤ ε/(s:ℝ)-ε/(s+1:ℝ) := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < (s:ℝ)*(s+1:ℝ) by positivity)
        convert u.le using 1
        field_simp
        ring
      push_cast
      linarith only [abs_sub_le (A (s+1)) (A s) (A r),v,ih]
  exact b.trans (sub_le_self _ (by positivity))

theorem integrate (h : Tendsto (increment A) atTop (𝓝 0)) :
    ∃ b, Tendsto (fun r : ℕ => (r:ℝ) * (A r-b)) atTop (𝓝 0) := by
  have m : CauchySeq A := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε p
    have l : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨r,u,v⟩ := ((tail h zero_lt_one).and (l.eventually (gt_mem_nhds p))).exists
    exact ⟨r,fun s hs => by rw [Real.dist_eq]; exact lt_of_le_of_lt (u s hs) v⟩
  obtain ⟨b,l⟩ := cauchySeq_tendsto_of_complete m
  refine ⟨b,Metric.tendsto_nhds.mpr fun ε p => ?_⟩
  filter_upwards [tail h (half_pos p),eventually_gt_atTop 0] with r u pr
  have g := le_of_tendsto (l.sub_const (A r)).abs
    ((eventually_ge_atTop r).mono fun s hs => u s hs)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm,mul_comm]
  exact lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mp g) (half_lt_self p)

/-- The additive choice of origin cancels out of the final criterion. -/
def primitive (F : ℕ → ℝ) (r : ℕ) := ∑ i ∈ Finset.range r, F i

theorem step (F : ℕ → ℝ) (r : ℕ) : primitive F (r+1) - primitive F r = F r := by
  simp [primitive,Finset.sum_range_succ]

theorem inverse (h : Tendsto (scaled F σ) atTop (𝓝 c)) :
    ∃ b, expansion (primitive F) σ b c := by
  let A (r : ℕ) := primitive F r - σ*r + c/(r:ℝ)
  have e : Tendsto (increment A) atTop (𝓝 0) := by
    have u : Tendsto (fun r : ℕ => (1:ℝ)/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have l := (h.mul (u.const_add 1)).sub_const c
    rw [add_zero,mul_one,sub_self] at l
    refine l.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r pr
    have z := step F r
    have p : (0:ℝ) < r := by positivity
    simp only [increment,A,scaled,Nat.cast_add,Nat.cast_one]
    rw [sub_eq_iff_eq_add.mp z]
    field_simp
    ring
  obtain ⟨b,u⟩ := integrate e
  refine ⟨b,?_⟩
  have l := u.sub_const c
  rw [zero_sub] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r pr
  unfold A
  field_simp
  ring

theorem discrete_iff (m : ∃ n : ℕ, AntitoneOn F (Ici n)) :
    Tendsto (scaled F σ) atTop (𝓝 c) ↔ ∃ b, expansion (primitive F) σ b c := by
  refine ⟨inverse,?_⟩
  rintro ⟨b,h⟩
  apply correction h
  obtain ⟨n,m⟩ := m
  refine supports_of_bounds (n := n) (fun r _ => (step F r).le) fun r hr => ?_
  rw [step]
  exact m hr (hr.trans (Nat.le_succ r)) (Nat.le_succ r)

def forceData (p : Loops) (F : ℕ → ℝ) :=
  Tendsto p.denominator atTop atTop ∧ ∀ R, 0 < R → p.staticForce R (F R)

theorem criterion {M : Type*} (loops : M → Loops)
    (m : ∀ i F, forceData (loops i) F → ∃ n : ℕ, AntitoneOn F (Ici n)) :
    UnsolvedTargets.confiningStringForce loops ↔
      ∃ i F, forceData (loops i) F ∧ ∃ σ b, 0 < σ ∧
        expansion (primitive F) σ b (Real.pi/12) := by
  constructor
  · rintro ⟨i,d,F,g,σ,p,_,u⟩
    obtain ⟨b,h⟩ := inverse (F := F) (σ := σ) u
    exact ⟨i,F,⟨d,g⟩,σ,b,p,h⟩
  rintro ⟨i,F,g,σ,b,p,h⟩
  have u := (discrete_iff (m i F g)).mpr ⟨b,h⟩
  exact ⟨i,g.1,F,g.2,σ,p,leading u,u⟩

end
end Theory.ForceTauberian
