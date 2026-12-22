import math.ScalarTransfer

/-!
# Removing the time mesh in the scalar transfer operators

When two half-clocks approach the same positive physical time, their
squares give identical operators. Indeed the squared norms of translated
vectors are bounded and midpoint convex along clocks. A nonzero difference
at an infinitesimal separation could be amplified without leaving that
physical time. This argument allows either parity for each half-clock.
-/
namespace Theory.PhysicalTime
open ScalarTransfer ForwardShift BulkState PositiveTime QuarticLattice
open Filter Topology Real
open QuarticTori (sizes)

open scoped InnerProductSpace Fin.CommRing
noncomputable section
variable {s u : ℝ} {a b c : Step}

def delay (v : Clock) (n : ℕ) := (v n : ℝ)*spacing n
def At (a : Step) (s : ℝ) := Tendsto (delay a.v) sizes (𝓝 s)

theorem At.add (h : At a s) (k : At b u) : At (a.add b) (s+u) := by
  unfold At at *
  exact (h.add k).congr' (Eventually.of_forall fun n => by
    simp [Step.add,delay,add_mul])

theorem accurate (hs : 0 < s) : At (half s hs) (s/2) := by
  have upper : Tendsto (fun n => s/2+spacing n) sizes (𝓝 (s/2)) := by
    simpa using (QuarticTori.joint.1.const_add (s/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := s/2)) upper (fun n => ?_) (fun n => ?_)
  · change s/2 ≤ (rounded (s/2) n:ℝ)*spacing n
    rw [spacing,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  change (rounded (s/2) n:ℝ)*spacing n ≤ s/2+spacing n
  rw [rounded,spacing,← div_eq_mul_inv,div_le_iff₀ (by positivity),add_mul,
    inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Extend the segment from b to a once more, staying at the same physical time. -/
theorem prolong (hs : 0 < s) (h : At a s) (k : At b s) :
    ∃ c : Step, At c s ∧ b.v+c.v =ᶠ[sizes] a.v+a.v := by
  let v := a.v+a.v-b.v
  have q : Tendsto (fun n => delay a.v n + delay a.v n - delay b.v n) sizes (𝓝 s) := by
    simpa only [add_sub_cancel_right] using
      (((show Tendsto _ _ _ from h).add h).sub k)
  have p := q.eventually_const_le hs
  have w : ∀ᶠ n in sizes, b.v n ≤ a.v n+a.v n := by
    filter_upwards [p] with n hn
    simp only [delay,← add_mul,sub_nonneg] at hn
    exact_mod_cast le_of_mul_le_mul_right hn (MassiveGreen.spacing_pos n)
  have t : Tendsto (delay v) sizes (𝓝 s) := by
    apply q.congr'
    filter_upwards [w] with n hn
    simp only [delay,v,Pi.sub_apply,Pi.add_apply,Nat.cast_sub hn,Nat.cast_add,sub_mul,add_mul]
  have z : Size (s/2) v := by
    obtain ⟨C,hC⟩ := a.size.plus a.size
    refine ⟨C,?_⟩
    filter_upwards [hC,t.eventually_const_le (half_lt_self hs)] with n hn tn
    exact ⟨(Nat.sub_le _ _).trans hn.1,tn⟩
  refine ⟨⟨s/2,v,half_pos hs,z⟩,t,?_⟩
  filter_upwards [w] with n hn
  exact Nat.add_sub_of_le hn

end
end Theory.PhysicalTime
