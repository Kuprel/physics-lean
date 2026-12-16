import FromAxioms.BubbleBoundary
import FromAxioms.ScalarPhaseSpace

/-!
# The first nontrivial optical identity in massive λφ⁴ scattering

Use the subtracted one-loop Feynman-parameter amplitude with a real
local counterterm. The s-channel cut runs between two roots in the
unit interval. In forward kinematics t=0 and u=4m²−E² contribute no
absorptive part. The tree amplitude is −λ.
-/
namespace FromAxioms.Optical
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open Real Set

def lo (m E : ℝ) := (1 - beta m E)/2
def hi (m E : ℝ) := (1 + beta m E)/2

variable {m E : ℝ}

theorem factor (hm : 0 < m) (hE : 2*m < E) (x : ℝ) :
    denom m (E^2) x = E^2 * ((x-lo m E)*(x-hi m E)) := by
  have hp : 0 < E := by linarith
  unfold denom lo hi beta
  field_simp
  linear_combination 4 * radius_sq hm hE

theorem negative (hm : 0 < m) (hE : 2*m < E) (x : ℝ) :
    denom m (E^2) x < 0 ↔ x ∈ Ioo (lo m E) (hi m E) := by
  have hp : 0 < E := by linarith
  have hl : lo m E < hi m E := by unfold lo hi; linarith [(beta_bounds hm hE).1]
  have he : ∀ y : ℝ, E^2*y < 0 ↔ y < 0 := fun y => by
    rw [mul_neg_iff]
    simp [sq_pos_of_pos hp,not_lt.mpr (sq_nonneg E)]
  rw [factor hm hE,he,mul_neg_iff,mem_Ioo]
  constructor
  · rintro (⟨h,h'⟩|⟨h,h'⟩) <;> constructor <;> linarith
  · rintro ⟨h,h'⟩
    exact Or.inl ⟨by linarith,by linarith⟩

theorem open_channel (hm : 0 < m) (hE : 2*m < E) :
    Tendsto (fun ε => (bubble m (E^2) ε).im) (𝓝[>] 0) (𝓝 (-π * beta m E)) := by
  have hp : 0 < E := by linarith
  have hn : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), denom m (E^2) x ≠ 0 := by
    filter_upwards [Measure.ae_ne _ (lo m E),Measure.ae_ne _ (hi m E)] with x h₁ h₂
    rw [factor hm hE]
    exact mul_ne_zero (by positivity) (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
  have hb := beta_bounds hm hE
  have hi' : Ioo (lo m E) (hi m E) ⊆ Icc (0:ℝ) 1 := by
    rintro x ⟨hx,hy⟩
    unfold lo at hx
    unfold hi at hy
    exact ⟨by linarith,by linarith⟩
  have he : (fun x => if denom m (E^2) x < 0 then -π else 0) =
      (Ioo (lo m E) (hi m E)).indicator (fun _ => -π) := by
    ext x
    simp [Set.indicator,negative hm hE]
  have ht := absorption m _ hn
  rw [he,setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hi',
    setIntegral_const,Real.volume_real_Ioo,show hi m E - lo m E = beta m E by
      unfold hi lo; ring,max_eq_left hb.1.le,smul_eq_mul,mul_comm] at ht
  exact ht


/-- Real local terms, including the choice of subtraction point, are
absorbed in c. The bubble includes the graph symmetry factor 1/2. -/
def forwardAmplitude (m E g c ε : ℝ) : ℂ :=
  (-(g:ℂ) + c) - (g^2/(32*π^2) : ℝ) •
    (bubble m (E^2) ε + bubble m 0 ε + bubble m (4*m^2-E^2) ε)

def treeCut (m E g ε : ℝ) : ℝ :=
  1 / (Nat.factorial 2 : ℝ) * (-g)^2 * phaseWindow m E ε

theorem scalar_optical (hm : 0 < m) (hE : 2*m < E) (g c : ℝ) :
    let rate := g^2 * beta m E / (16*π)
    Tendsto (fun ε => 2*(forwardAmplitude m E g c ε).im) (𝓝[>] 0) (𝓝 rate) ∧
    Tendsto (treeCut m E g) (𝓝[>] 0) (𝓝 rate) := by
  have hu : 4*m^2-E^2 ≤ 0 := by linarith [above hm hE]
  have h := ((open_channel hm hE).add (closed_channel hm (s := 0) le_rfl)).add
    (closed_channel hm hu)
  constructor
  · have ht := ((h.const_mul (g^2/(32*π^2))).neg).const_mul 2
    have he : 2 * (-(g^2/(32*π^2) * (-π * beta m E + 0 + 0))) =
        g^2 * beta m E / (16*π) := by field_simp; ring
    rw [he] at ht
    refine ht.congr' (Eventually.of_forall fun ε => ?_)
    simp only [forwardAmplitude,Complex.sub_im,Complex.add_im,Complex.neg_im,
      Complex.ofReal_im,Complex.smul_im,smul_eq_mul]
    ring
  · have ht := (phase_space hm hE).const_mul (1/(Nat.factorial 2 : ℝ) * (-g)^2)
    rw [show 1/(Nat.factorial 2 : ℝ) * (-g)^2 * (beta m E / (8*π)) =
      g^2 * beta m E / (16*π) by norm_num [Nat.factorial]; ring] at ht
    exact ht


end
end FromAxioms.Optical
