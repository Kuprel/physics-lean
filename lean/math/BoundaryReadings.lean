import math.BTZCount
import math.HorizonCalibration

/-!
# Cylinder energies and exchange of thermal cycles

The stress calibration uses the Schwarzian of the coordinate map. At
finite resolution the experiment compares one oriented plaquette with
the same plaquette after a quarter turn. A bijection on configurations
and a second bijection on faces give equality of the regulated sums.
Pass to the measured trace limits, then construct the two-temperature
spectrum used in the black hole count.
-/

namespace Theory
noncomputable section
open Filter Topology Real ModularSpectrum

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

namespace BoundaryReadings
variable {ι : Type*} {T : Data ι} {c : ℝ}

def leftArg (z : ℂ) : ℂ := -(2 * π * Complex.I) * z
def rightArg (z : ℂ) : ℂ := (2 * π * Complex.I) * z
def torus (T : Data ι) (τ σ : ℂ) : ℂ := trace T (leftArg τ) (rightArg σ)

theorem real_trace (T : Data ι) (b d : ℝ) :
    trace T b d = (partition T.left T.right b d : ℂ) := by
  unfold trace partition
  rw [Complex.ofReal_tsum]
  simp only [weight,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_neg]

/-- Convergence propagates to colder temperatures when both energy
coordinates have a common finite lower bound. -/
theorem colder {p q : ι → ℝ} {l b d B D : ℝ}
    (floor : ∀ i, l ≤ p i ∧ l ≤ q i)
    (atOnePair : Summable (weight p q b d)) (hb : b ≤ B) (hd : d ≤ D) :
    Summable (weight p q B D) := by
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _
    (atOnePair.mul_left (exp (-(B-b)*l - (D-d)*l)))
  intro i
  simp only [weight,← exp_add,exp_le_exp]
  linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (floor i).1),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (floor i).2)]

/-- The partition function is a totalized series. It is zero on
nonsummable inputs. Every summable instance with a state is positive. -/
theorem positive_iff_summable (p q : ι → ℝ) (i : ι) (b d : ℝ) :
    0 < partition p q b d ↔ Summable (weight p q b d) := by
  constructor
  · intro h
    by_contra e
    exact h.ne' (tsum_eq_zero_of_not_summable e)
  intro h
  exact h.tsum_pos (fun _ => (exp_pos _).le) i (exp_pos _)

/-- A single nonzero reading and the cycle relation suffice. First
move to colder arguments, then use the duality to get arbitrarily
hot arguments. This also treats a mixed hot and cold pair. -/
theorem all_temperatures {p q : ι → ℝ} {l b₀ d₀ : ℝ} (i : ι)
    (floor : ∀ j, l ≤ p j ∧ l ≤ q j)
    (cycle : ∀ b d, 0 < b → 0 < d →
      partition p q b d = partition p q (dual b) (dual d))
    (detected : partition p q b₀ d₀ ≠ 0) :
    ∀ b d, 0 < b → 0 < d → Summable (weight p q b d) := by
  have first : Summable (weight p q b₀ d₀) := by
    by_contra h
    exact detected (tsum_eq_zero_of_not_summable h)
  intro b d hb hd
  have enlarge (x y : ℝ) (hx : 0 < x) :
      ∃ z, 0 < z ∧ y ≤ z ∧ dual z ≤ x := by
    have h : 0 < dual x := by unfold dual; positivity
    let z := max y (dual x)
    have hz : 0 < z := h.trans_le (le_max_right _ _)
    refine ⟨z,hz,le_max_left _ _,?_⟩
    rw [dual,div_le_iff₀ hz,mul_comm x z]
    exact (div_le_iff₀ hx).mp (le_max_right y (dual x))
  obtain ⟨B,posB,loB,hiB⟩ := enlarge b b₀ hb
  obtain ⟨D,posD,loD,hiD⟩ := enlarge d d₀ hd
  have pos := (positive_iff_summable p q i B D).mpr (colder floor first loB loD)
  rw [cycle B D posB posD] at pos
  exact colder floor ((positive_iff_summable p q i _ _).mp pos) hiB hiD

theorem summable_complex {b d : ℂ}
    (hb : 0 < b.re) (hd : 0 < d.re)
    (finite : ∀ x y, 0 < x → 0 < y → Summable (weight T.left T.right x y)) :
    Summable fun i => Complex.exp (-b * (T.left i) - d * (T.right i)) := by
  apply Summable.of_norm
  apply (finite _ _ hb hd).congr
  intro i
  simp [weight,Complex.norm_exp,Complex.mul_re]

theorem cycle_of_limit
    (rule : ∀ n, localRule (T.W n))
    (limit : ∀ b d : ℂ, 0 < b.re → 0 < d.re →
      Tendsto (fun n => lattice n (T.W n) b d) atTop (𝓝 (trace T b d)))
    {b d : ℂ}
    (hb : 0 < b.re) (hd : 0 < d.re) :
    trace T b d = trace T (swapCycle b) (swapCycle d) := by
  have h := limit _ _ hb hd
  have eq : (fun n => lattice n (T.W n) b d) =
      fun n => lattice n (T.W n) (swapCycle b) (swapCycle d) :=
    funext fun n => finite_sum (rule n) hb hd n
  rw [eq] at h
  exact tendsto_nhds_unique h (limit _ _ (swap_pos hb) (swap_pos hd))

theorem modular_of_cycle
    (cycle : ∀ {b d : ℂ}, 0 < b.re → 0 < d.re →
      trace T b d = trace T (swapCycle b) (swapCycle d)) {τ σ : ℂ}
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
  rw [cycle ht0 hs0,l,r]

theorem thermal_of_cycle
    (cycle : ∀ {b d : ℂ}, 0 < b.re → 0 < d.re →
      trace T b d = trace T (swapCycle b) (swapCycle d))
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    partition T.left T.right b d = partition T.left T.right (dual b) (dual d) := by
  have e := cycle (b := (b : ℂ)) (d := (d : ℂ)) hb hd
  have cast (z : ℝ) : swapCycle z = (dual z : ℂ) := by
    rw [swapCycle,dual,Complex.ofReal_div]
  rw [cast,cast,real_trace,real_trace] at e
  exact Complex.ofReal_injective e
end BoundaryReadings
end
end Theory
