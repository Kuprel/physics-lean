import FromAxioms.FermionStress
import FromAxioms.FermionReadout

/-!
# A counterexample with a detector confined to a light sheet

The free chiral channel is in the zero transverse momentum mode
on unit transverse area. The incoming particle and hole are global
finite-energy packets. Only the receiver is restricted to the slab.
The transverse measure can be any probability measure. The optical
equations here are the first variation used in the null-slab bound.

The classical lower bound holds. Without a preparation restriction
the proposed upper bound fails even with a strictly contracting sheet.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open NullSlab

def coord (D : Setup) (s : ℝ) := D.a + (D.b-D.a)*s

theorem slab (D : Setup) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    coord D s ∈ Icc D.a D.b := by
  unfold coord
  constructor <;> nlinarith [D.width,hs.1,hs.2]

/-- Affine reparametrization contributes the square of the interval
length to the null-null component. The initial expansion is −δ. -/
def pencil (D : Setup) (ℏ δ : ℝ) : Pencil where
  A s := 1-δ*s
  θ _ := -δ
  T s := (D.b-D.a)^2 * stress ℏ (meanKernel D) (coord D s)

theorem no_source (D : Setup) (ℏ δ : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (pencil D ℏ δ).T s = 0 := by
  simp only [pencil,stress,(stress_zero D ℏ (slab D hs)).1.limUnder_eq,mul_zero]

theorem optics (D : Setup) (G ℏ : ℝ) {δ : ℝ} (hd : 0 ≤ δ) : Focusing G (pencil D ℏ δ) where
  area s _ := by
    simpa [pencil] using (((hasDerivAt_id' s).const_mul δ).const_sub 1)
  ray s hs := by
    rw [no_source D ℏ δ hs,mul_zero]
    exact hasDerivAt_const s (-δ)
  stress := by
    refine IntervalIntegrable.congr ?_ (intervalIntegrable_const (c := (0:ℝ)))
    rw [uIoc_of_le zero_le_one]
    exact fun s hs => (no_source D ℏ δ (Ioc_subset_Icc_self hs)).symm
  contracting _ _ := neg_nonpos.mpr hd

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def loss (D : Setup) (ℏ δ : ℝ) :=
  area μ (fun _ => pencil D ℏ δ) 0 - area μ (fun _ => pencil D ℏ δ) 1

theorem geometry (D : Setup) (G ℏ : ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    Sheet G ℏ μ (fun _ => pencil D ℏ δ) ∧ loss μ D ℏ δ = δ := by
  refine ⟨⟨Eventually.of_forall (fun _ => optics D G ℏ hd),integrable_const _,
    integrable_const _,integrable_const _⟩,?_⟩
  simp [loss,area,pencil]

/-- Arbitrarily small strictly positive area loss. Every probability
and the decoding error are computed from the very same pair of states
that sources the light sheet. -/
theorem counterexample {G ℏ η : ℝ} (hg : 0 < G) (hh : 0 < ℏ) (ht : 0 < η) :
    ∃ (D : Setup) (δ : ℝ), 0 < δ ∧ δ < min 1 η ∧
      (∀ b, Slater (occupied D b) ∧ finiteEnergy (orbital D b)) ∧
      tsupport D.detector ⊆ Ioo D.a D.b ∧
      Sheet G ℏ μ (fun _ => pencil D ℏ δ) ∧ loss μ D ℏ δ = δ ∧
      (∀ b y, 0 ≤ read D b y) ∧ (∀ b, ∑ y, read D b y = 1) ∧
      0 < ε D ∧ ε D < 1/2 ∧
      log 2 - binEntropy (ε D) - ε D * log (2-1) ≤ received D ∧
      loss μ D ℏ δ / (4*G*ℏ) < received D := by
  obtain ⟨D⟩ := exists_setup
  obtain ⟨hl,hu⟩ := information_strict D
  have hi := hl.trans_le hu
  obtain ⟨δ,hd,hδ⟩ := exists_between (show 0 < min (min 1 η) (received D*(4*G*ℏ)) by
    positivity)
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hδ
  obtain ⟨hs,ha⟩ := geometry μ D G ℏ hd.le
  refine ⟨D,δ,hd,hx,fun b => ⟨states D b,?_⟩,D.inside,hs,ha,(law D).1,(law D).2,
    (better_than_chance D).1,(better_than_chance D).2,hu,?_⟩
  · cases b
    · exact (energy D).2
    · exact (energy D).1
  · rw [ha]
    exact (div_lt_iff₀ (by positivity)).mpr hy


end
end FromAxioms.NullFermion
