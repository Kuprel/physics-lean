import FromAxioms.PlaneWard
import FromAxioms.SharpSmears

/-!
# Rotating a time-localized probe

The derivative of the normalizing bump can grow as the interval shrinks.
We isolate this term before taking any limits.
-/
namespace FromAxioms.SharpBump
open Filter Topology MeasureTheory Set
open SmearFourth (Weak)
open BulkDistribution (Plane Test)
open SliceApprox (ρ bump smooth near smooth_apply)
open SliceSections (sectionAt insert)
open PlaneWard (generator X T X_read T_read)
open PlaneAction (rotation)
open SliceSmooth (time space)
noncomputable section
variable {t r : ℝ}

theorem deriv_at (s : ℝ) (hr : 0 < r) (u : ℝ) :
    HasDerivAt (ρ s hr) (deriv (ρ s hr) u) u :=
  (((bump s hr).contDiff_normed (μ := volume) (n := 1)).differentiable (by simp) u).hasDerivAt

theorem outside (s : ℝ) (hr : 0 < r) {u : ℝ} (h : u ∉ Icc s (s+r)) :
    ρ s hr =ᶠ[𝓝 u] (fun _ => 0) := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with x hx
  by_contra p
  have j := near s hr p
  exact hx ⟨j.1.le,j.2.le⟩

theorem horizontal (f : Test) (u x : ℝ) :
    HasDerivAt (fun y => f (u,y)) (space f (u,x)) x := by
  have a : HasDerivAt (fun y => (u,y)) ((0,1) : Plane) x :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' x)
  exact (f.hasFDerivAt (u,x)).comp_hasDerivAt x a

theorem commute (f : Test) : time (X f) = X (time f) := by
  ext z
  obtain ⟨u,x⟩ := z
  have b := SliceSmooth.point (X f) u x
  simp only [X_read] at b ⊢
  exact b.unique ((SliceSmooth.point f u x).const_mul x)

def probe (f : Test) (s : ℝ) (hr : 0 < r) := generator rotation (smooth f s hr)

theorem read (f : Test) (s : ℝ) (hr : 0 < r) (u x : ℝ) :
    probe f s hr (u,x) =
      deriv (ρ s hr) u * X f (u,x) +
      ρ s hr u * (time (X f) (u,x) - u * space f (u,x)) := by
  have a := SliceSmooth.point (smooth f s hr) u x
  have b := horizontal (smooth f s hr) u x
  simp only [smooth_apply] at a b
  have d := a.unique ((deriv_at s hr u).mul (SliceSmooth.point f u x))
  have e := b.unique ((horizontal f u x).const_mul (ρ s hr u))
  change X (time (smooth f s hr)) (u,x) + (-1:ℝ) * T (space (smooth f s hr)) (u,x) = _
  rw [X_read,T_read,d,e,commute,X_read,X_read]
  ring

theorem zero (f : Test) (s : ℝ) (hr : 0 < r) {u : ℝ} (h : u ∉ Icc s (s+r)) (x : ℝ) :
    probe f s hr (u,x) = 0 := by
  have p := outside s hr h
  have d := (deriv_at s hr u).unique ((hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq p)
  rw [read,d,p.eq_of_nhds,zero_mul,zero_mul,add_zero]

theorem compact (f : Test) {s : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    SliceIntegral.CompactTime (probe f s hr) := by
  refine ⟨s+r,by positivity,fun u hu => zero f s hr ?_⟩
  intro h
  rw [abs_of_nonneg (hs.trans h.1)] at hu
  exact hu.not_ge h.2

theorem split (ht : Weak t) (f : Test) (s : ℝ) (hr : 0 < r) (u : ℝ) :
    insert ht (probe f s hr) u =
      deriv (ρ s hr) u • insert ht (X f) u +
      ρ s hr u • (insert ht (time (X f)) u - u • insert ht (space f) u) := by
  have e : sectionAt u (probe f s hr) =
      deriv (ρ s hr) u • sectionAt u (X f) +
      ρ s hr u • (sectionAt u (time (X f)) - u • sectionAt u (space f)) := by
    ext x
    rw [SliceSections.apply,read]
    change _ = deriv (ρ s hr) u * ((1+|x|)^2 * X f (u,x)) +
      ρ s hr u * ((1+|x|)^2 * time (X f) (u,x) - u * ((1+|x|)^2 * space f (u,x)))
    ring
  unfold SliceSections.insert
  rw [e,map_add,map_smul,map_smul,map_sub,map_smul]

end
end FromAxioms.SharpBump
