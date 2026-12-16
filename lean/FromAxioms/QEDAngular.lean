import FromAxioms.QEDParameter

/-!
# Four-dimensional angular reduction

The centered numerators have degree at most two in the loop momentum.
Use the degree-two spherical rule giving weight 1/8 to each signed
coordinate axis. Its first moment vanishes, and its second moment is
r²/4 times the Euclidean metric. Higher angular moments are never used.
-/
namespace FromAxioms.QEDLoop
noncomputable section
open Real MeasureTheory Set Filter Topology
open QEDScattering (SpinMatrix Four)
open Complex (I)
open Matrix (trace)

def axis (r : ℝ) (i : Fin 4) : Four := r • unit i

def mean (r : ℝ) (f : Four → ℝ) :=
  (∑ i, (f (axis r i) + f (axis (-r) i))) / 8

theorem axis_pair (a : Four) (r : ℝ) (i : Fin 4) :
    pair a (axis r i) = r * a i := by
  rw [pair_comm]
  simp [axis,pair,unit,Pi.single_apply,ite_mul]

theorem axis_sq (r : ℝ) (i : Fin 4) : pair (axis r i) (axis r i) = r^2 := by
  rw [axis_pair]
  simp [axis,unit,sq]

theorem moments (a b : Four) (r : ℝ) :
    mean r (pair a) = 0 ∧
    mean r (fun z => pair a z * pair b z) = r^2 / 4 * pair a b := by
  simp only [mean,axis_pair]
  simp only [pair,Fin.sum_univ_four]
  constructor <;> ring

def transverse (a b q : Four) := pair a b * pair q q - pair a q * pair b q

theorem gauge (a q : Four) : transverse q a q = 0 ∧ transverse a q q = 0 := by
  rw [transverse,transverse,pair_comm q a]
  constructor <;> ring

def centered (a b q : Four) (M x : ℝ) (z : Four) :=
  tensor a b (shift z (1-x) q) (shift z (-x) q) M

theorem even_terms (a b q z : Four) (M x : ℝ) :
    centered a b q M x z + centered a b q M x (-z) =
      4 * (pair a z * pair b z) - 2 * pair a b * (pair z z + photonD M (pair q q) x) +
        4 * u x * transverse a b q := by
  have hn (v : Four) : pair v (-z) = -pair v z := by simp [pair,Finset.sum_neg_distrib]
  have hm (v : Four) : pair (-z) v = -pair z v := by rw [pair_comm,hn,pair_comm]
  simp only [centered,tensor,right_shift,left_shift,photonD,transverse,hn,hm,pair_comm q z,u]
  ring

theorem angular (a b q : Four) (M x r : ℝ) :
    mean r (centered a b q M x) =
      -(r^2/2+photonD M (pair q q) x) * pair a b + 2*u x * transverse a b q := by
  have he (i : Fin 4) : axis (-r) i = -axis r i := neg_smul _ _
  simp only [mean,he,even_terms,axis_sq]
  simp only [axis_pair]
  simp only [Fin.sum_univ_four,pair]
  ring


theorem shift_sl (z p : Four) (x : ℝ) : sl (shift z x p) = sl z + (x:ℂ) • sl p := by
  simp only [sl,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,
    Complex.ofReal_mul,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

def direct (m x : ℝ) (p z : Four) :=
  ∑ i, γ i * numerator m (shift z (1-x) p) * γ i

def average (m x : ℝ) (p : Four) :=
  (4*(m:ℂ)) • (1 : SpinMatrix) + (2*(1-(x:ℂ))*I) • sl p

theorem self_average (m x : ℝ) (p z : Four) :
    (1/2:ℂ) • (direct m x p z + direct m x p (-z)) = average m x p := by
  have hn : sl (-z) = -sl z := by simp [sl,Finset.sum_neg_distrib]
  rw [direct,direct,self_energy,self_energy,shift_sl,shift_sl,hn,average]
  push_cast
  module

/-- Signed heavy masses ±h have a common denominator and weighted
numerator mass m. Subtracting this combination cuts off the electron
line without changing either component of the averaged numerator. -/
theorem regulator_average {h : ℝ} (hh : 0 < h) (m x : ℝ) (p : Four) :
    ((1 + (m:ℂ)/h)/2) • average h x p +
      ((1 - (m:ℂ)/h)/2) • average (-h) x p = average m x p := by
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold average
  push_cast
  simp only [smul_add,smul_smul,add_add_add_comm _ (_ • sl p),← add_smul]
  congr 2 <;> field_simp <;> ring


end
end FromAxioms.QEDLoop
