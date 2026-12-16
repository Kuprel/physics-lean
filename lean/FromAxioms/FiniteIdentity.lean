import FromAxioms.FiniteEdge
import FromAxioms.PacketUniqueness

/-!
# Uniqueness and linearity in arbitrary finite time dimension

Starting with the positive Euclidean gaps, the one-variable identity
theorem frees one coordinate at a time. The resulting uniqueness
propagates finite linear relations to the tested real-time boundary.
-/
namespace FromAxioms.FiniteIdentity
open HeatWords (domain)
open HeatBoundary (lower)
open FiniteEdge SchwartzEdge Set Filter Topology MeasureTheory
open FiniteTube (axis)
noncomputable section

variable {ι : Type} [Fintype ι]

theorem identity {W V : (ι → ℂ) → ℂ} (a : DifferentiableOn ℂ W (domain ι))
    (b : DifferentiableOn ℂ V (domain ι))
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = V (axis s)) :
    EqOn W V (domain ι) := by
  classical
  have step (S : Finset ι) (z : ι → ℂ) (p : z ∈ domain ι)
      (q : ∀ i, i ∉ S → ∃ s : ℝ, 0 < s ∧ z i = PacketUniqueness.axis s) :
      W z = V z := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose s hs e using fun i => q i (Finset.notMem_empty i)
      rw [show z = axis s from funext e]
      exact h s hs
    | @insert i S hi ih =>
      let path := fun w : ℂ => fun j : ι => if j = i then w else z j
      have d : Differentiable ℂ path := by
        apply differentiable_pi.mpr
        intro j
        by_cases k : j = i <;> simp [path,k]
      have m : MapsTo path lower (domain ι) := by
        intro w hw j
        unfold path
        split
        · exact hw
        · exact p j
      have l : EqOn (W ∘ path) (V ∘ path) lower := by
        refine PacketUniqueness.identity (a.comp d.differentiableOn m)
          (b.comp d.differentiableOn m) (fun s hs => ih _ (m (PacketUniqueness.below hs)) ?_)
        intro j hj
        by_cases k : j = i
        · exact ⟨s,hs,by simp [path,k]⟩
        simpa only [path,if_neg k] using q j (by simp [k,hj])
      have e : path (z i) = z := by
        funext j
        by_cases k : j = i <;> simp [path,k]
      simpa only [Function.comp_apply,e] using l (p i)
  exact fun z p => step Finset.univ z p (by simp)

abbrev Moments (ι : Type) := (ι → ℝ) → ℂ
abbrev Distribution (ι : Type) [Fintype ι] := Test ι →L[ℂ] ℂ

def Represents (M : Moments ι) (L : Distribution ι) : Prop :=
  ∃ W : (ι → ℂ) → ℂ, DifferentiableOn ℂ W (domain ι) ∧
    (∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = M s) ∧
    (∀ (p : Test ι) (y : ℝ), 0 < y → y ≤ 1 → Integrable (fun x => p x * slice W y x)) ∧
    ∀ p : Test ι, Tendsto (pairing (slice W) p) (𝓝[>] 0) (𝓝 (L p))

variable {M N : Moments ι} {L R : Distribution ι}

theorem unique (a : Represents M L) (b : Represents N R)
    (h : ∀ s : ι → ℝ, (∀ i, 0 < s i) → M s = N s) : L = R := by
  obtain ⟨W,f,u,_,l⟩ := a
  obtain ⟨V,g,v,_,k⟩ := b
  have j := identity f g (fun s p => (u s p).trans ((h s p).trans (v s p).symm))
  apply ContinuousLinearMap.ext
  intro p
  refine tendsto_nhds_unique ((l p).congr' ?_) (k p)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have w (x : ι → ℝ) : W (point y x) = V (point y x) := j (FiniteEdge.mem hy x)
  simp only [pairing,slice,w]

theorem zero : Represents (ι := ι) 0 0 := by
  refine ⟨fun _ => 0,differentiableOn_const _,by simp,by simp [slice],fun p => ?_⟩
  unfold pairing slice
  simp

theorem add (a : Represents M L) (b : Represents N R) : Represents (M+N) (L+R) := by
  obtain ⟨W,f,u,i,l⟩ := a
  obtain ⟨V,g,v,j,k⟩ := b
  refine ⟨fun z => W z+V z,f.add g,fun s p => congrArg₂ (·+·) (u s p) (v s p),
    fun p y hy q => ?_,fun p => ?_⟩
  · simp only [slice,mul_add]
    exact (i p y hy q).add (j p y hy q)
  · refine ((l p).add (k p)).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with y hy
    simp only [pairing,slice,mul_add]
    exact (integral_add (i p y hy.1 hy.2) (j p y hy.1 hy.2)).symm

theorem scale (c : ℂ) (a : Represents M L) : Represents (c • M) (c • L) := by
  obtain ⟨W,f,u,i,l⟩ := a
  refine ⟨fun z => c*W z,f.const_mul c,fun s p => congrArg (c*·) (u s p),
    fun p y hy q => ?_,fun p => ?_⟩
  · simp only [slice,mul_left_comm (p _) c]
    exact (i p y hy q).const_mul c
  · refine ((l p).const_smul c).congr (fun y => ?_)
    simp only [pairing,slice,mul_left_comm (p _) c,integral_const_mul,smul_eq_mul]

/-- Finite relations can be proved entirely at positive Euclidean gaps. -/
theorem relation {κ : Type} (s : Finset κ) (c : κ → ℂ)
    (m : κ → Moments ι) (l : κ → Distribution ι) (a : ∀ i, Represents (m i) (l i))
    (b : Represents N R)
    (e : ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∑ i ∈ s, c i * m i x = N x) :
    ∑ i ∈ s, c i • l i = R := by
  have k (t : Finset κ) : Represents (∑ i ∈ t, c i • m i) (∑ i ∈ t, c i • l i) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | @insert i t h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact add (scale _ (a i)) ih
  exact unique (k s) b (fun x p => by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e x p)

end
end FromAxioms.FiniteIdentity
