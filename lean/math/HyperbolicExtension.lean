import math.HyperbolicCone

/-!
# Smooth extension near a compact part of a chart
-/
namespace Theory.Hyperbolic
noncomputable section
open Retarded Poynting MaxwellPotential Electrodynamics MeasureTheory Set Filter Topology Real
open scoped ContDiff

section Cutoff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E}

structure Cutoff (K U : Set E) where
  w : E → ℝ
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  support : tsupport w ⊆ U
  equal : ∀ p ∈ K, w =ᶠ[𝓝 p] 1

def cutoff (hk : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) : Cutoff K U := by
  apply Classical.choice
  obtain ⟨L,hl,hkl,hlu⟩ := exists_compact_between hk ho h
  obtain ⟨w,e,z,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n:=⊤) hk.isClosed hkl
  exact ⟨⟨w,contMDiff_iff_contDiff.mp w.contMDiff,HasCompactSupport.intro hl z,
    (closure_minimal (fun x hx => by exact by_contra fun hn => hx (z x hn)) hl.isClosed).trans hlu,
    fun _ hp => e.filter_mono (nhds_le_nhdsSet hp)⟩⟩

omit [FiniteDimensional ℝ E]
namespace Cutoff
variable (χ : Cutoff K U)

theorem extend {g : E → ℝ} (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ (χ.w * g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p ∈ U
  · exact χ.smooth.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds h))
  have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@χ.support p) h)
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    (hz.mono fun y e => by simp only [Pi.mul_apply,e,Pi.zero_apply,zero_mul])

theorem germ (g : E → ℝ) {p} (hp : p ∈ K) : χ.w*g =ᶠ[𝓝 p] g :=
  (χ.equal p hp).mono fun y e => by simp only [Pi.mul_apply,e,Pi.one_apply,one_mul]

end Cutoff
end Cutoff

variable {ι : Type} {A B : Coeff ι} {K U : Set Event}

def SmoothOn (A : Coeff ι) (U : Set Event) :=
  ∀ b i j, ContDiffOn ℝ ∞ (A.entry b i j) U

def truncate (χ : Cutoff K U) (A : Coeff ι) : Coeff ι where
  entry b i j := χ.w * A.entry b i j
  symm k i j := by rw [A.symm k i j]

theorem compact_coeff (χ : Cutoff K U) (ho : IsOpen U) (ha : SmoothOn A U) :
    (truncate χ A).In (Prod.snd '' tsupport χ.w) := by
  intro b i j
  refine ⟨χ.extend ho (ha b i j),fun p hp => ?_⟩
  have z : χ.w p = 0 := by_contra fun h => hp ⟨p,subset_tsupport _ h,rfl⟩
  exact mul_eq_zero_of_left z _

def AgreesAt (A B : Coeff ι) (p : Event) :=
  ∀ b i j, A.entry b i j p = B.entry b i j p

theorem truncate_agrees (χ : Cutoff K U) (A : Coeff ι) {p} (hp : p ∈ K) :
    AgreesAt (truncate χ A) A p :=
  fun _ _ _ => (χ.germ _ hp).eq_of_nhds

variable [Fintype ι] {p : Event} {u v : Vector ι}

theorem first_congr {f g : Scalar} (he : f =ᶠ[𝓝 p] g) (b) :
    first b f p = first b g p := by
  cases b with
  | none => exact he.eq_of_nhds
  | some _ => rw [first,first,dir,dir,he.fderiv_eq]

theorem spatial_congr (h : AgreesAt A B p) (he : ∀ i, u i =ᶠ[𝓝 p] v i) (i) :
    spatial A u i p = spatial B v i p := by
  simp only [spatial,action,Finset.sum_apply,Pi.mul_apply,h _ _ _,first_congr (he _)]

theorem causal_congr {c : Speed} (h : AgreesAt A B p) (hb : CausalAt B c p) :
    CausalAt A c p := by
  intro v ξ
  simpa only [symbol,h _ _ _] using hb v ξ

end
end Theory.Hyperbolic
