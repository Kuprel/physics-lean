import FromAxioms.SliceIntegral
import FromAxioms.BulkPackets
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Positive time approximation of a sharp field

A one-sided bump suffices even at the reflecting wall. The approximation
is in the ordinary state norm after multiplication by any fixed element
of the algebra. We use the integral identity once and positivity to
bound the squared error by its average over sharp insertions.
-/
namespace FromAxioms.SliceApprox
open Filter Topology Metric MeasureTheory
open BulkDistribution (Plane Test Φ Bounded)
open BulkState (algebra state)
open BulkPackets (Slab)
open SliceSections (sectionAt insert)
open SmearFourth (Weak)
open scoped ContDiff
noncomputable section
variable {t s r : ℝ} (ht : Weak t)

theorem continuity (f : Test) (s : ℝ) (a : algebra ht) :
    Tendsto (fun u => state ht (((insert ht f u - insert ht f s) * a)^2)) (𝓝 s) (𝓝 0) := by
  have q := SliceSections.continuous_time f
  have b := Bounded.const (Y := ℝ) ht (a^2)
  have c : Bounded ht (insert ht f) := SliceField.bounded_field ht q id
  have p := SliceField.small ht (Bounded.mul ht c b) s continuous_id q
  have l := SliceField.small ht (Bounded.const ht (insert ht f s * a^2)) s continuous_id q
  have e := p.sub l
  rw [sub_zero] at e
  apply e.congr
  intro u
  rw [← map_sub]
  apply congrArg (state ht)
  change (insert ht f u - insert ht f s) * (insert ht f u * a^2) -
    (insert ht f u - insert ht f s) * (insert ht f s * a^2) = _
  ring

def bump (s : ℝ) (hr : 0 < r) : ContDiffBump (s+r/2) :=
  ⟨r/4,r/2,by positivity,by linarith⟩

def ρ (s : ℝ) (hr : 0 < r) := (bump s hr).normed volume

theorem near (s : ℝ) (hr : 0 < r) {u : ℝ} (h : ρ s hr u ≠ 0) : s < u ∧ u < s+r := by
  change u ∈ Function.support ((bump s hr).normed volume) at h
  rw [ContDiffBump.support_normed_eq,mem_ball,Real.dist_eq] at h
  change |u - (s+r/2)| < r/2 at h
  constructor <;> linarith only [abs_lt.mp h]

def smooth (f : Test) (s : ℝ) (hr : 0 < r) : Test :=
  SchwartzMap.smulLeftCLM ℝ (fun z : Plane => ρ s hr z.1) f

theorem smooth_apply (f : Test) (s : ℝ) (hr : 0 < r) (z : Plane) :
    smooth f s hr z = ρ s hr z.1 * f z := by
  have a : Function.HasTemperateGrowth (ρ s hr) :=
    (bump s hr).hasCompactSupport_normed.hasTemperateGrowth (bump s hr).contDiff_normed
  have b : Function.HasTemperateGrowth (fun z : Plane => ρ s hr z.1) :=
    a.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  rw [smooth, SchwartzMap.smulLeftCLM_apply_apply b,smul_eq_mul]

theorem slab (f : Test) (hs : 0 ≤ s) (hr : 0 < r) : Slab (smooth f s hr) := by
  refine ⟨⌈s+r⌉₊,fun z p => ?_⟩
  rw [smooth_apply] at p
  have h := near s hr (left_ne_zero_of_mul p)
  exact ⟨hs.trans h.1.le,h.2.le.trans (Nat.le_ceil _)⟩

theorem compact (f : Test) (hs : 0 ≤ s) (hr : 0 < r) :
    SliceIntegral.CompactTime (smooth f s hr) := by
  refine ⟨s+r,by positivity,fun u hu x => ?_⟩
  rw [smooth_apply]
  apply mul_eq_zero_of_left
  by_contra h
  have p := near s hr h
  rw [abs_of_nonneg (hs.trans p.1.le)] at hu
  exact p.2.not_ge hu.le

theorem linear (f : Test) (s : ℝ) (hr : 0 < r) (u : ℝ) :
    insert ht (smooth f s hr) u = ρ s hr u • insert ht f u := by
  have e : sectionAt u (smooth f s hr) = ρ s hr u • sectionAt u f := by
    ext x
    rw [SliceSections.apply,smooth_apply]
    change (1+|x|)^2 * (ρ s hr u * f (u,x)) = ρ s hr u * ((1+|x|)^2 * f (u,x))
    ring
  unfold SliceSections.insert
  rw [e,map_smul]

theorem bound (f : Test) (hs : 0 ≤ s) (hr : 0 < r) (a : algebra ht)
    {B : ℝ} (p : ∀ u, s < u → u < s+r → state ht (insert ht f u * a) ≤ B) :
    state ht (Φ ht (smooth f s hr) * a) ≤ B := by
  have h := compact f hs hr
  have k : Integrable (ρ s hr) volume := (bump s hr).integrable_normed
  have e : ∫ u, ρ s hr u * B = B := by
    rw [integral_mul_const,ρ,ContDiffBump.integral_normed,one_mul]
  rw [SliceIntegral.integral ht a h]
  refine le_trans ?_ e.le
  apply integral_mono (SliceIntegral.integrable ht a h) (k.mul_const B)
  intro u
  change state ht (insert ht (smooth f s hr) u * a) ≤ ρ s hr u * B
  rw [linear,smul_mul_assoc,map_smul,smul_eq_mul]
  by_cases q : ρ s hr u = 0
  · rw [q,zero_mul,zero_mul]
  have b := near s hr q
  exact mul_le_mul_of_nonneg_left (p u b.1 b.2) ((bump s hr).nonneg_normed u)

theorem error (f : Test) (hs : 0 ≤ s) (hr : 0 < r) (a : algebra ht)
    {ε : ℝ} (p : ∀ u, s < u → u < s+r →
      state ht (((insert ht f u - insert ht f s) * a)^2) ≤ ε) :
    state ht (((Φ ht (smooth f s hr) - insert ht f s) * a)^2) ≤ ε := by
  let y := (Φ ht (smooth f s hr) - insert ht f s) * a
  let z := insert ht f s
  let A := a*y
  have b (u : ℝ) (l : s < u) (h : u < s+r) :
      state ht (insert ht f u * A) ≤
        state ht (z*A) + (ε + state ht (y^2))/2 := by
    have q := BulkState.positive ht ((insert ht f u - z)*a-y)
    have e : ((insert ht f u - z)*a-y)^2 =
        ((insert ht f u - z)*a)^2 + y^2 -
          ((insert ht f u*A - z*A) + (insert ht f u*A - z*A)) := by
      unfold A
      ring
    rw [e,map_sub,map_add,map_add,map_sub] at q
    change _ ≤ state ht (z*A) + (ε + state ht (y^2))/2
    have v : state ht (((insert ht f u - z)*a)^2) ≤ ε := p u l h
    linarith only [q,v]
  have c := bound ht f hs hr A b
  have e : Φ ht (smooth f s hr) * A = z*A + y^2 := by unfold A y z; ring
  rw [e,map_add] at c
  change state ht (y^2) ≤ _
  linarith only [c]

theorem approximate (f : Test) (hs : 0 ≤ s) (a : algebra ht) {ε : ℝ} (p : 0 < ε) :
    ∃ g : Test, Slab g ∧ state ht (((Φ ht g - insert ht f s) * a)^2) < ε := by
  obtain ⟨r,hr,b⟩ := Metric.tendsto_nhds_nhds.mp (continuity ht f s a) (ε/2) (half_pos p)
  refine ⟨smooth f s hr,slab f hs hr,lt_of_le_of_lt (error ht f hs hr a ?_) (half_lt_self p)⟩
  intro u hu h
  have q := b (show dist u s < r by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hu)]; linarith)
  rw [Real.dist_eq,sub_zero] at q
  exact (le_abs_self _).trans q.le

end
end FromAxioms.SliceApprox
