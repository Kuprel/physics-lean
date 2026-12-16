import FromAxioms.FermionSea
import FromAxioms.FermionEnergy

/-!
# Vacuum-subtracted kernels of the particle and the hole

The local stress is calculated from the same occupied projections
as the readout. The smearing identity holds for all Schwartz tests.
In particular it does not use the size of the observed signal.
-/
namespace FromAxioms.NullFermion
noncomputable section
open Real MeasureTheory Set Filter Topology FourierTransform
open scoped SchwartzMap ComplexConjugate InnerProductSpace

def packet (D : Setup) (b : Bool) := if b then upper D.g else lower D.g
def orbital (D : Setup) (b : Bool) := if b then particle D.g else hole D.g
def orientation (b : Bool) : ℂ := if b then 1 else -1

def coefficient (D : Setup) (b : Bool) :=
  orientation b / (‖orbital D b‖:ℂ)^2

def kernel (D : Setup) (b : Bool) (x y : ℝ) : ℂ :=
  coefficient D b * wave (packet D b) x * conj (wave (packet D b) y)

theorem smearing (D : Setup) (b : Bool) (h k : Test) :
    ⟪mode h,(occupied D b - sea) (mode k)⟫_ℂ =
      ∫ x, ∫ y, conj (h x) * kernel D b x y * k y := by
  have ht (f : Test) : ⟪mode f,orbital D b⟫_ℂ =
      ∫ x, conj (f x) * wave (packet D b) x := by
    cases b
    · exact overlap f (lower_int _) (hole_ae _)
    · exact overlap f (upper_int _) (particle_ae _)
  have hs : (occupied D b - sea) (mode k) =
      (coefficient D b * conj ⟪mode k,orbital D b⟫_ℂ) • orbital D b := by
    rw [inner_conj_symm]
    cases b
    · change sea (mode k) - ray (hole D.g) (mode k) - sea (mode k) =
        ((-1 : ℂ) / (‖hole D.g‖:ℂ)^2 * ⟪hole D.g,mode k⟫_ℂ) • hole D.g
      rw [sub_right_comm,sub_self,zero_sub,ray_apply,← neg_smul]
      congr 1
      ring
    · change sea (mode k) + ray (particle D.g) (mode k) - sea (mode k) =
        ((1 : ℂ) / (‖particle D.g‖:ℂ)^2 * ⟪particle D.g,mode k⟫_ℂ) • particle D.g
      rw [add_sub_cancel_left,ray_apply]
      congr 1
      ring
  rw [hs,inner_smul_right,ht,ht,← integral_conj]
  have he (x y : ℝ) :
      conj (h x) * kernel D b x y * k y =
      (conj (h x) * wave (packet D b) x) *
        (coefficient D b * conj (conj (k y) * wave (packet D b) y)) := by
    rw [kernel,map_mul,starRingEnd_self_apply]
    ring
  simp only [he,integral_const_mul,integral_mul_const]
  ring

def meanKernel (D : Setup) (x y : ℝ) := (kernel D true x y + kernel D false x y)/2

theorem cancellation (D : Setup) {x y : ℝ} (hx : x ∉ tsupport D.g)
    (hy : y ∉ tsupport D.g) : meanKernel D x y = 0 := by
  have he := congrArg (fun x : ℝ => (x:ℂ)) (balanced D)
  simp only [Complex.ofReal_pow] at he
  simp only [meanKernel,kernel,packet,coefficient,orbital,orientation,if_true,Bool.false_eq_true,
    if_false,D.cancel hx,D.cancel hy,map_neg,he]
  ring


end
end FromAxioms.NullFermion
