import FromAxioms.AreaCapacity
import FromAxioms.RadiationChannel
import FromAxioms.Schwarzschild

/-!
# A reversible finite register at a sequence of Schwarzschild areas

Take one qubit per area increment 4 G ℏ log 2. This specifies a model,
without inferring that real horizons have that spectrum. A unitary swap
transfers an arbitrary pure message, a basis test reads the classical
labels, and the reference heat transfer exactly accounts for the entropy.
At a saturated area, no smaller admissible interior can hide an erased
input behind a fixed full-rank radiation state.
-/
namespace FromAxioms.HorizonRegisters
open AreaCapacity Matrix Real Filter Set RadiationChannel
open scoped Topology
noncomputable section

def count (n : ℕ) : ℕ := 2^(n+1)
def mass (G h : ℝ) (n : ℕ) := Real.sqrt (log (count n) * h / (4 * π * G))
def size (G h : ℝ) (n : ℕ) := Scales.area G 1 (mass G h n) / (4*(G*h))

theorem grows (n : ℕ) : 1 < count n := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)

theorem level (n : ℕ) : 0 < log (count n) :=
  log_pos (by exact_mod_cast grows n)

variable {G h : ℝ}

theorem area (hg : 0 < G) (hh : 0 < h) (n : ℕ) : size G h n = log (count n) := by
  have hl := level n
  rw [size,Scales.area,mass,Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem saturation (hg : 0 < G) (hh : 0 < h) :
    Tendsto (size G h) atTop atTop ∧ (∀ n, 0 < count n ∧ log (count n) ≤ size G h n) ∧
      Tendsto (fun n => log (count n) / size G h n) atTop (𝓝 1) := by
  rw [show size G h = (fun n => log (count n)) from funext (area hg hh)]
  refine ⟨?_,fun n => ⟨zero_lt_one.trans (grows n),le_rfl⟩,?_⟩
  · exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).comp
        (tendsto_add_atTop_nat 1)))
  · simp_rw [div_self (level _).ne']
    exact tendsto_const_nhds

theorem deficits (hg : 0 < G) (hh : 0 < h) (n : ℕ) :
    let N : ℕ := ⌊exp (size G h n)⌋₊
    size G h n - log N = 0 ∧ log N - log (count n) = 0 := by
  have hn := zero_lt_one.trans (grows n)
  simp [area hg hh,Real.exp_log (show (0:ℝ) < count n by positivity)]

/-- A reversible transfer of all amplitudes. The left register is reset
to its initial blank value, independently of the message. -/
theorem transfer (W : ℕ) (blank : Fin W) :
    ∃ U : Matrix (Fin W × Fin W) (Fin W × Fin W) ℂ, Uᴴ * U = 1 ∧
      ∀ ψ : Fin W → ℂ, U *ᵥ (fun x => if x.2 = blank then ψ x.1 else 0) =
        (fun x => if x.1 = blank then ψ x.2 else 0) := by
  let σ : Equiv.Perm (Fin W × Fin W) := Equiv.prodComm _ _
  refine ⟨σ.permMatrix ℂ,?_,fun ψ => ?_⟩
  · rw [conjTranspose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one]
  · rw [permMatrix_mulVec]
    rfl

def system (G h : ℝ) (n : ℕ) := register G h (count n) (grows n).le

theorem feasible (hg : 0 < G) (hh : 0 < h) (n : ℕ) :
    let M := mass G h n
    let R := system G h n
    Admissible R G h (Schwarzschild.sphereArea (2*G*M)) ∧
      IsGreatest {W | R.reads W} (count n) ∧
      ∃ p : Transfer M, R.available M p ∧ (∀ m ∈ Ioo 0 M, p.cost G h m = 1) ∧
        p.net = Shannon.stateEntropy 1
          (∑ i : Fin (count n), (1 / (count n : ℂ)) • Matrix.single i i 1)
          (Shannon.levelRead (count n)) := by
  intro M R
  have hp := zero_lt_one.trans (grows n)
  have net : (reference G h M).net = log (count n) :=
    (reference_net hg hh).trans (area hg hh n)
  have heat : HeatLaw R G h := by
    intro m p ha t ht
    change p = reference G h m at ha
    rw [ha,reference_cost hg hh ht.1]
  rw [Schwarzschild.horizon_area]
  refine ⟨Or.inr ⟨?_,heat⟩,⟨show count n ≤ count n from le_rfl,fun _ hw => hw⟩,
    reference G h M,rfl,fun _ hm => reference_cost hg hh hm.1,?_⟩
  · intro W hw hW
    refine ⟨M,reference G h M,rfl,Real.sqrt_nonneg _,le_rfl,?_⟩
    rw [record_entropy hW,net]
    exact log_le_log (by positivity) (by exact_mod_cast (show W ≤ count n from hw))
  · rw [perfect_readout_levels hp,record_entropy hp,net]

theorem no_hidden_copy (hg : 0 < G) (hh : 0 < h) (n : ℕ) (D : Region)
    {A : ℝ} (hd : Admissible D G h A) (ha : A < Scales.area G 1 (mass G h n))
    {r b : ℕ} (hr : 0 < r) (hb : D.reads b)
    (V : Encoder (count n) r b) (p : Fin r → ℝ) (hp : ∀ i, 0 < p i) :
    ¬Erases V p := by
  intro he
  obtain ⟨W,hw,hfit⟩ := area_limited_information hg hh hd
  have hn : count n ≤ W := (Nat.le_mul_of_pos_right (count n) hr).trans
    ((capacity he (fun i => (hp i).ne')).trans (hw.2 hb))
  have le := (Real.log_le_iff_le_exp (show 0 < (count n : ℝ) by
    exact_mod_cast zero_lt_one.trans (grows n))).mpr
      ((show (count n : ℝ) ≤ W by exact_mod_cast hn).trans hfit)
  rw [← area hg hh n] at le
  exact (div_lt_div_of_pos_right ha (by positivity : 0 < 4*(G*h))).not_ge le

end
end FromAxioms.HorizonRegisters
