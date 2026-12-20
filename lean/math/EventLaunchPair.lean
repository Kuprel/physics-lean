import math.EventLaunchLimit
import math.EventNormalPair

/-!
# The launch tide from two transition probabilities per event

The signed position response supplies an internal time scale
to first order, while the spread supplies curvature to second
order. The decoder uses no numerical times. The probe need
not be a normal mode and its force need not be constant.
-/
namespace Theory.EventGeometry.Crossing
noncomputable section
open Real Set Filter Topology

open Matrix JacobiEvolution Coupled Spherical

abbrev Pair := ℝ × ℝ
def dial (p : Pair) := Normal.response p.1 p.2
def estimate (p : Pair) := Normal.tide p.1 p.2

variable {m : ℕ} [NeZero m] (F : Tidal m) (i : Fin m)

def measure (t : ℝ) : Pair :=
  ((sample F t).base i,(sample F t).position i i)

theorem reads (t : ℝ) : dial (measure F i t) = B F t i i ∧
    Relational.cost (measure F i t).1 = F.width 0 t i i := by
  refine ⟨congrArg (fun M : Screen m => M i i) (read_B F t),?_⟩
  rw [measure,sample_eq]
  simp only [encode,Relational.cost,log_exp,row_norm F i]
  field_simp

theorem pace :
    Tendsto (fun t => dial (measure F i t) / t) (𝓝[≠] 0) (𝓝 1) := by
  simp_rw [(reads F i _).1]
  exact displacement F i

theorem launch :
    Tendsto (fun t => estimate (measure F i t)) (𝓝[≠] 0) (𝓝 (F.K 0 i i)) := by
  have q := ((expansion F i).div ((pace F i).pow 2) (by norm_num : (1:ℝ)^2 ≠ 0)).const_sub 1
  rw [one_pow,div_one,sub_sub_cancel] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  have e : t ≠ 0 := h
  change 1-((F.width 0 t i i-1)/t^2)/(dial (measure F i t)/t)^2 =
    1+(1-Relational.cost (measure F i t).1)/dial (measure F i t)^2
  rw [(reads F i t).2,div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 e)]
  ring

abbrev Stream := ℕ → Pair
def read (p : Stream) := limUnder atTop (fun n => estimate (p n))

def Samples (p : Stream) (F : Tidal m) (i : Fin m) :=
  ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝[≠] 0) ∧ ∀ n, p n = measure F i (τ n)

variable {F i}

theorem Samples.recover {p : Stream} (a : Samples p F i) :
    read p = F.K 0 i i := by
  obtain ⟨τ,h,c⟩ := a
  unfold read
  exact (((launch F i).comp h).congr' (Eventually.of_forall fun n =>
    congrArg estimate (c n).symm)).limUnder_eq

end
end Theory.EventGeometry.Crossing
