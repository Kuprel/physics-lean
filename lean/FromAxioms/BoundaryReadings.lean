import FromAxioms.BTZCount
import FromAxioms.PhysicalSources
import FromAxioms.HorizonCalibration

/-!
# Cylinder energies and exchange of thermal cycles

The stress calibration uses the Schwarzian of the coordinate map. At
finite resolution the experiment compares one oriented plaquette with
the same plaquette after a quarter turn. A bijection on configurations
and a second bijection on faces give equality of the regulated sums.
Pass to the measured trace limits, then construct the two-temperature
spectrum used in the black hole count.
-/

namespace FromAxioms
noncomputable section
open Filter Topology Real ModularSpectrum SourceNode

namespace BoundaryReadings

def schwarzian (f : ℝ → ℝ) (x : ℝ) :=
  deriv (deriv (deriv f)) x / deriv f x -
    (3:ℝ)/2 * (deriv (deriv f) x / deriv f x)^2

def stress (c h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv f x)^2 * (h / (f x)^2) + c / 12 * schwarzian f x

theorem exponential (c h x : ℝ) :
    stress c h Real.exp x = h - c / 24 := by
  have d : deriv Real.exp = Real.exp := funext fun t => (Real.hasDerivAt_exp t).deriv
  have nz := (Real.exp_pos x).ne'
  unfold stress schwarzian
  simp only [d,div_self nz]
  field_simp
  ring

/-- Keep the two chiral inverse temperatures independent. -/
def swapCycle (b : ℂ) := ((4 * π^2 : ℝ) : ℂ) / b

theorem swap_pos {b : ℂ} (hb : 0 < b.re) : 0 < (swapCycle b).re := by
  have hn : b ≠ 0 := by rintro rfl; simp at hb
  rw [swapCycle,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im]
  have h := Complex.normSq_pos.mpr hn
  simp only [zero_mul,zero_div,add_zero]
  positivity

abbrev Side (n : ℕ) := ZMod (n+1)
abbrev Grid (n : ℕ) := Side n × Side n
abbrev Config (n k : ℕ) := Grid n → Fin k
abbrev UnitWeight (k : ℕ) := ℂ → ℂ → Fin k → Fin k → Fin k → Fin k → ℂ

variable {n k : ℕ}

def turn (n : ℕ) : Equiv.Perm (Grid n) where
  toFun s := (-s.2, s.1)
  invFun s := (s.2, -s.1)
  left_inv s := by simp
  right_inv s := by simp

def face (n : ℕ) : Equiv.Perm (Grid n) where
  toFun s := (-s.2 - 1, s.1)
  invFun s := (s.2, -(s.1 + 1))
  left_inv s := by simp
  right_inv s := by simp

def rotate (n k : ℕ) : Equiv.Perm (Config n k) :=
  Equiv.arrowCongr (turn n) (Equiv.refl (Fin k))

def cell (W : UnitWeight k) (b d : ℂ) (a : Config n k) (s : Grid n) :=
  W b d (a s) (a (s.1 + 1, s.2)) (a (s.1 + 1, s.2 + 1)) (a (s.1, s.2 + 1))

def lattice (n : ℕ) (W : UnitWeight k) (b d : ℂ) :=
  ∑ a : Config n k, ∏ s : Grid n, cell W b d a s

def localRule (W : UnitWeight k) : Prop :=
  ∀ b d : ℂ, 0 < b.re → 0 < d.re → ∀ i j l m,
    W b d i j l m = W (swapCycle b) (swapCycle d) m i j l

theorem rotate_cell {W : UnitWeight k} (rule : localRule W)
    {b d : ℂ} (hb : 0 < b.re) (hd : 0 < d.re) (a : Config n k) (s : Grid n) :
    cell W b d a s = cell W (swapCycle b) (swapCycle d) (rotate n k a) (face n s) := by
  rcases s with ⟨x,y⟩
  unfold cell
  rw [rule _ _ hb hd]
  simp [rotate,Equiv.arrowCongr,turn,face,sub_eq_add_neg,add_comm]

theorem finite_sum {W : UnitWeight k} (rule : localRule W)
    {b d : ℂ} (hb : 0 < b.re) (hd : 0 < d.re) (n : ℕ) :
    lattice n W b d = lattice n W (swapCycle b) (swapCycle d) := by
  apply Fintype.sum_equiv (rotate n k)
  intro a
  exact Fintype.prod_equiv (face n) _ _ (rotate_cell rule hb hd a)

structure Data (ι : Type*) where
  h : ι → ℝ
  hbar : ι → ℝ
  left : ι → ℝ
  right : ι → ℝ
  vac : ι
  labels : ℕ → ℕ
  W : ∀ n, UnitWeight (labels n)

variable {ι : Type*}

def trace (T : Data ι) (b d : ℂ) : ℂ :=
  ∑' i, Complex.exp (-b * (T.left i) - d * (T.right i))

end BoundaryReadings

open BoundaryReadings

/-- Plane vacuum, local anomalous stress response, convergence of
thermal traces and rotation of a single cell in the regulator. -/
structure SourceNode.A19.boundaryTest {ι : Type*} (c : ℝ) (T : Data ι) : Prop where
  charge : 0 < c
  positive : ∀ i, 0 ≤ T.h i ∧ 0 ≤ T.hbar i
  vacuum : T.h T.vac = 0 ∧ T.hbar T.vac = 0
  response : ∀ i x, T.left i = stress c (T.h i) Real.exp x ∧
    T.right i = stress c (T.hbar i) Real.exp x
  cell : ∀ n, localRule (T.W n)
  finite : ∀ b d, 0 < b → 0 < d → Summable (weight T.left T.right b d)
  limit : ∀ b d : ℂ, 0 < b.re → 0 < d.re →
    Tendsto (fun n => lattice n (T.W n) b d) atTop (𝓝 (trace T b d))

namespace BoundaryReadings
variable {ι : Type*} {T : Data ι} {c : ℝ}

theorem shift (lab : A19.boundaryTest c T) (i : ι) :
    T.left i = T.h i - c/24 ∧ T.right i = T.hbar i - c/24 := by
  simpa only [exponential] using lab.response i 0

theorem summable_trace (lab : A19.boundaryTest c T) {b d : ℂ}
    (hb : 0 < b.re) (hd : 0 < d.re) :
    Summable fun i => Complex.exp (-b * (T.left i) - d * (T.right i)) := by
  apply Summable.of_norm
  apply (lab.finite _ _ hb hd).congr
  intro i
  simp [weight,Complex.norm_exp,Complex.mul_re]

theorem cycle (lab : A19.boundaryTest c T) {b d : ℂ}
    (hb : 0 < b.re) (hd : 0 < d.re) :
    trace T b d = trace T (swapCycle b) (swapCycle d) := by
  have h := lab.limit _ _ hb hd
  have eq : (fun n => lattice n (T.W n) b d) =
      fun n => lattice n (T.W n) (swapCycle b) (swapCycle d) :=
    funext fun n => finite_sum (lab.cell n) hb hd n
  rw [eq] at h
  exact tendsto_nhds_unique h (lab.limit _ _ (swap_pos hb) (swap_pos hd))

def leftArg (z : ℂ) : ℂ := -(2 * π * Complex.I) * z
def rightArg (z : ℂ) : ℂ := (2 * π * Complex.I) * z
def torus (T : Data ι) (τ σ : ℂ) : ℂ := trace T (leftArg τ) (rightArg σ)

theorem modular (lab : A19.boundaryTest c T) {τ σ : ℂ}
    (ht : 0 < τ.im) (hs : σ.im < 0) :
    torus T τ σ = torus T (-1/τ) (-1/σ) := by
  have ht' : τ ≠ 0 := by rintro rfl; simp at ht
  have hs' : σ ≠ 0 := by rintro rfl; simp at hs
  have ht0 : 0 < (leftArg τ).re := by
    simp [leftArg,Complex.mul_re,Complex.mul_im]
    positivity
  have hs0 : 0 < (rightArg σ).re := by
    simp [rightArg,Complex.mul_re,Complex.mul_im]
    nlinarith [mul_neg_of_pos_of_neg Real.pi_pos hs]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have l : swapCycle (leftArg τ) = leftArg (-1/τ) := by
    unfold swapCycle leftArg
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have r : swapCycle (rightArg σ) = rightArg (-1/σ) := by
    unfold swapCycle rightArg
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  unfold torus
  rw [cycle lab ht0 hs0,l,r]

theorem real_trace (T : Data ι) (b d : ℝ) :
    trace T b d = (partition T.left T.right b d : ℂ) := by
  unfold trace partition
  rw [Complex.ofReal_tsum]
  simp only [weight,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_neg]

theorem thermal (lab : A19.boundaryTest c T) (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    partition T.left T.right b d = partition T.left T.right (dual b) (dual d) := by
  have e := cycle lab (b := (b : ℂ)) (d := (d : ℂ)) hb hd
  have cast (z : ℝ) : swapCycle z = (dual z : ℂ) := by
    rw [swapCycle,dual,Complex.ofReal_div]
  rw [cast,cast,real_trace,real_trace] at e
  exact Complex.ofReal_injective e

/-- Construct every field of the spectrum required by the Cardy estimate. -/
def spectrum (lab : A19.boundaryTest c T) : Spectrum ι c where
  p := T.left
  q := T.right
  positive := lab.charge
  floor i := by
    rw [(shift lab i).1,(shift lab i).2]
    constructor <;> linarith [(lab.positive i).1,(lab.positive i).2]
  vac := T.vac
  ground := by
    rw [(shift lab T.vac).1,(shift lab T.vac).2,lab.vacuum.1,lab.vacuum.2]
    constructor <;> ring
  finite := lab.finite
  modular := thermal lab

theorem modular_spectrum (lab : A19.boundaryTest c T) :
    (∀ i, T.left i = T.h i - c/24 ∧ T.right i = T.hbar i - c/24) ∧
    (∀ τ σ : ℂ, 0 < τ.im → σ.im < 0 → torus T τ σ = torus T (-1/τ) (-1/σ)) ∧
    (∀ b d, 0 < b → 0 < d →
      partition T.left T.right b d = partition T.left T.right (dual b) (dual d)) ∧
    Infinite ι :=
  ⟨shift lab,fun _ _ => modular lab,thermal lab,HorizonCalibration.infinite (spectrum lab)⟩

open Holography BTZCount

theorem horizon {L G p q : ℝ} (lab : A19.boundaryTest (brownHenneaux L G) T)
    (hL : 0 < L) (hG : 0 < G) (hq : |q| ≤ p)
    (h : CardyCount.Large (spectrum lab) (plus L G p q) (minus L G p q)) :
    |log (states (spectrum lab) p q : ℝ) - BTZ.entropy G p| ≤
      remainder (spectrum lab) p q :=
  BTZCount.horizon (spectrum lab) hL hG hq h

end BoundaryReadings
end
end FromAxioms
