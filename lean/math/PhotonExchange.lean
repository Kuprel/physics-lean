import math.PhotonScalar
import math.PhotonCovariance

/-!
# Exchange of the two chiral contractions at spacelike separation

An entry of either momentum matrix is real-linear in momentum.
Products of two such entries are local multipliers. Expanding the
two-test kernel then shows that interchanging the tests interchanges
the two chiralities. Their sum is symmetric.
-/
namespace Theory.MaxwellReadings.LightKernel
noncomputable section
open MeasureTheory SpinFrame Matrix PhotonField
open scoped ComplexConjugate InnerProductSpace

theorem Local.sum {I : Type*} (s : Finset I) (F : I → Four → ℂ)
    (h : ∀ i, Local (F i)) : Local (fun q => ∑ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor <;> intros <;> simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem linear_expansion (L : Four →ₗ[ℝ] ℂ) (q : Four) :
    L q = ∑ i, (q i : ℂ) * L (Pi.single i 1) := by
  have e : q = ∑ i, q i • (Pi.single i (1:ℝ) : Four) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i, q i • Pi.single i (1:ℝ)) := congrArg L e
    _ = _ := by simp [map_sum,Complex.real_smul]

theorem local_product (L M : Four →ₗ[ℝ] ℂ) : Local (fun q => L q * M q) := by
  have e : (fun q => L q * M q) = fun q => ∑ i, ∑ j,
      ((q i : ℂ) * (q j : ℂ)) * (L (Pi.single i 1) * M (Pi.single j 1)) := by
    funext q
    rw [linear_expansion L q,linear_expansion M q,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact Local.sum _ _ fun i => Local.sum _ _ fun j => (local_square i j).mul _

def entry (b : Bool) (i j : Fin 2) : Four →ₗ[ℝ] ℂ where
  toFun q := packed b q i j
  map_add' q r := by cases b <;> simp [packed]
  map_smul' c q := by cases b <;> simp [packed,Complex.real_smul]

theorem entry_swap (b : Bool) (q : Four) (i j : Fin 2) :
    packed (!b) q j i = packed b q i j := by
  have h (i j) : conj (pack q j i) = pack q i j :=
    congrArg (fun A : Mat => A i j) (hermitian q).eq
  cases b <;> simp [packed,h]

abbrev Indices := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
def piece (f k : Test) (b : Bool) (a : Indices) (p : Point) :=
  data (f (!b) a.2.1 a.2.2) (k b a.1.1 a.1.2) p *
    (packed b (cone p) a.1.1 a.2.1 * packed b (cone p) a.1.2 a.2.2)

theorem piece_integrable (f k : Test) (b : Bool) (a : Indices) :
    Integrable (piece f k b a) MaxwellPackets.μ :=
  (local_product (entry b a.1.1 a.2.1) (entry b a.1.2 a.2.2)).finite _ _

theorem pieces (f k : Test) (b : Bool) (p : Point) :
    kernel (adjointTest f) k b (cone p) = ∑ a, piece f k b a p := by
  simp only [kernel,Fintype.sum_prod_type,piece,data,testMatrix,of_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : adjointTest f b i j = conjugate (f (!b) i j) := rfl
  rw [e,frequency_reverse,mul_assoc]

theorem piece_exchange {f k : Test} (h : separated f k) (b : Bool) (a : Indices) :
    (∫ p, piece f k b a p ∂MaxwellPackets.μ) =
      ∫ p, piece k f (!b) a.swap p ∂MaxwellPackets.μ := by
  have dis : Apart (f (!b) a.2.1 a.2.2) (k b a.1.1 a.1.2) := by
    intro x y hx hy
    have uf : occupied f x :=
      ⟨!b,fun e => hx (congrArg (fun M : Mat => M a.2.1 a.2.2) e)⟩
    have uk : occupied k y :=
      ⟨b,fun e => hy (congrArg (fun M : Mat => M a.1.1 a.1.2) e)⟩
    rw [← SpinStatistics.interval_neg,neg_sub]
    exact h x y uf uk
  have e := (local_product (entry b a.1.1 a.2.1) (entry b a.1.2 a.2.2)).exchange dis
  refine e.trans ?_
  apply integral_congr_ae
  filter_upwards with p
  simp only [piece,Prod.fst_swap,Prod.snd_swap,Bool.not_not,entry_swap]
  rfl

theorem chiral_exchange {f k : Test} (h : separated f k) (b : Bool) :
    ⟪launch (adjointTest f) b,launch k b⟫_ℂ =
      ⟪launch (adjointTest k) (!b),launch f (!b)⟫_ℂ := by
  rw [pairing_integral,pairing_integral]
  simp_rw [pieces]
  rw [integral_finsetSum _ (fun a _ => piece_integrable f k b a),
    integral_finsetSum _ (fun a _ => piece_integrable k f (!b) a)]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (piece_exchange h b)

theorem exchange {f k : Test} (h : separated f k) : receive f (launch k) = receive k (launch f) := by
  rw [pairing_formula,pairing_formula,PiLp.inner_apply,PiLp.inner_apply]
  change (∑ b, ⟪launch (adjointTest f) b,launch k b⟫_ℂ) =
    ∑ b, ⟪launch (adjointTest k) b,launch f b⟫_ℂ
  rw [Fintype.sum_bool,Fintype.sum_bool,chiral_exchange h,chiral_exchange h,add_comm]
  rfl

end
end Theory.MaxwellReadings.LightKernel
