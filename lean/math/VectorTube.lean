import math.HeatWords
import math.TubeGrowth

/-!
# Uniform continuation of vector-valued cutoff families

The constants recording the norm bound and the rate on the imaginary
axes are explicit parameters. This allows the same polynomial bound
throughout bounded sets of spatial profiles. The three-lines argument
applies to Banach-valued functions.
-/
namespace Theory.VectorTube
open Complex Complex.HadamardThreeLines Filter Topology Metric
open HeatWords (domain)
open TwoTimeLimit (height height_pos height_ge ray sector reaches left_edge below)
open TubeGrowth (cost)
noncomputable section

variable {ι : Type} [Fintype ι]

def axis (s : ι → ℝ) := fun i => -(s i:ℂ)*I

def inside (a : ℝ) (z : ι → ℂ) : Prop := ∀ i, sector a (z i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem interpolate {f : (ι → ℂ) → E} {A B a : ℝ}
    (h : DifferentiableOn ℂ f (domain ι)) (c : Continuous f)
    (b : ∀ z, ‖f z‖ ≤ B) (l : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → ‖f (axis s)‖ ≤ A)
    (p : 0 < a) (q : a < 1) {z : ι → ℂ} (v : inside a z) :
    ‖f z‖ ≤ A ^ (1-a) * B ^ a := by
  let path := fun w : ℂ => fun i => ray a (z i) w
  let g := f ∘ path
  have d : Differentiable ℂ path := by
    apply differentiable_pi.mpr
    intro i
    change Differentiable ℂ (ray a (z i))
    unfold ray
    fun_prop
  have u : DifferentiableOn ℂ g (verticalStrip 0 1) :=
    h.comp d.differentiableOn (fun w hw i => below p (v i)
      (Set.Ioo_subset_Icc_self (show w.re ∈ Set.Ioo (0:ℝ) 1 from hw)))
  have j := norm_le_interp_of_mem_verticalClosedStrip₀₁' g (z := a)
    (show (a:ℂ).re ∈ Set.Icc (0:ℝ) 1 from ⟨p.le,q.le⟩)
    ⟨u,(c.comp d.continuous).continuousOn⟩
    (show BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) from
      ⟨B,by rintro _ ⟨w,_,rfl⟩; exact b _⟩)
    (a := A) (b := B) (by
      intro w hw
      choose s hs e using fun i => left_edge a (z i) (show w.re = 0 from hw)
      change ‖f (path w)‖ ≤ A
      rw [show path w = axis s from funext e]
      exact l s hs) (fun w _ => b _)
  have t : path (a:ℂ) = z := funext fun i => reaches p _
  simpa only [g,Function.comp_apply,t,ofReal_re] using j

structure Family (F : ℕ → (ι → ℂ) → E) (G : (ι → ℝ) → E) (r d : ℕ) (B C M : ℝ) : Prop where
  pos : 0 < r
  analytic : ∀ n, DifferentiableOn ℂ (F n) (domain ι)
  continuous : ∀ n, Continuous (F n)
  bound : 1 ≤ B ∧ ∀ n z, ‖F n z‖ ≤ B * height (r*n)
  rapid : 1 ≤ C ∧ 1 ≤ M ∧ ∀ (k n : ℕ) (s : ι → ℝ), (∀ i, 0 ≤ s i) →
    ‖F n (axis s) - G s‖ ≤ C*cost M d k / height (r*n)^k

variable {F : ℕ → (ι → ℂ) → E} {G : (ι → ℝ) → E} {r d : ℕ} {B C M : ℝ}

def delta (F : ℕ → (ι → ℂ) → E) (n : ℕ) (z : ι → ℂ) := F (n+1) z - F n z

theorem monotone (r n : ℕ) : height (r*n) ≤ height (r*(n+1)) := by
  unfold height
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _))

def scale (r d : ℕ) (B C M : ℝ) := (C+C)*(B*height r+B)*(2*M)^d

def Bound (W : (ι → ℂ) → E) (d : ℕ) (B : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (y : ℝ), 0 < y → y ≤ 1 → (∀ i, y ≤ -(z i).im) →
    ‖W z‖ * y^d ≤ B * (1+‖z‖)^d

theorem depth {z : ι → ℂ} (p : z ∈ domain ι) :
    ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ ∀ i, y < -(z i).im := by
  have u : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ i, y < -(z i).im :=
    eventually_all.mpr fun i => (eventually_lt_nhds (neg_pos.mpr (p i))).filter_mono
      nhdsWithin_le_nhds
  exact ((show ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Set.Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and
    u).exists.imp fun _ h => ⟨h.1.1,h.1.2,h.2⟩

theorem open_domain : IsOpen (domain ι) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  change ∀ᶠ w in 𝓝 z, ∀ i, (w i).im < 0
  exact eventually_all.mpr fun i => ((continuous_im.comp (continuous_apply i)).tendsto z
    ).eventually_lt_const (h i)

def value (F : ℕ → (ι → ℂ) → E) (z : ι → ℂ) :=
  F 0 z + ∑' n, delta F n z

end
end Theory.VectorTube
