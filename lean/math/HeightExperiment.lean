import math.HeightRates
import math.HeightPanel

/-!
# The finite-height experiment and its two limiting products
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {N k l a b : ℕ} [NeZero N]

def experiment (h : k ≤ N) (g : l ≤ N) (a b : ℕ) (y : ℝ) : Panel :=
  ⟨bulk h [a+b] y,bulk h [a,b] y,bulk g [a+b] y,bulk g [a,b] y⟩

def matrixExperiment (h : k ≤ N) (g : l ≤ N) (a b : ℕ) (y : ℝ) : Panel :=
  ⟨matrix h [a+b] y,matrix h [a,b] y,matrix g [a+b] y,matrix g [a,b] y⟩

def distantPanel (h : k ≤ N) (g : l ≤ N) (a b : ℕ) : Panel :=
  ⟨far h (a+b),farPair h a b,far g (a+b),farPair g a b⟩

theorem same (h : k ≤ N) (g : l ≤ N) (a b : ℕ) {y : ℝ} (hy : 0 < y) :
    matrixExperiment h g a b y = experiment h g a b y := by
  simp only [matrixExperiment,experiment,compare _ _ hy]

theorem zero_row (h : k ≤ N) (g : l ≤ N) (e : k-(a+b) = 1 ∨ l-(a+b) = 1) (y : ℝ) :
    (experiment h g a b y).det = 0 ∧ (experiment h g a b y).read = none := by
  have z {j : ℕ} (p : j ≤ N) (s : j-(a+b) = 1) :
      bulk p [a+b] y = 0 ∧ bulk p [a,b] y = 0 :=
    ⟨(absent p _ (by simpa using s) y).2,(absent p _ (by simpa using s) y).2⟩
  rcases e with e|e
  · simp [Panel.det,Panel.read,experiment,(z h e).1,(z h e).2]
  simp [Panel.det,Panel.read,experiment,(z g e).1,(z g e).2]

variable (h : k ≤ N) (g : l ≤ N) (u : 2 ≤ a) (v : 2 ≤ b)
  (d : a+b ≤ k) (e : k < l)
include u v d e

theorem balances :
    far h (a+b) * farPair g a b = farPair h a b * far g (a+b) := by
  rw [shares h d u v,shares g (d.trans e.le) u v]
  ring

theorem neutral : (distantPanel h g a b).det = 0 :=
  sub_eq_zero.mpr (balances h g u v d e)

theorem complete_iff :
    (distantPanel h g a b).complete ↔ k-(a+b) ≠ 1 ∧ l-(a+b) ≠ 1 := by
  have m := either_absent h d u v
  have n := either_absent g (d.trans e.le) u v
  simp only [Panel.complete,distantPanel,ne_eq,m.1,m.2,n.1,n.2,and_self,and_iff_right_iff_imp]
  tauto

theorem stable (x : k-(a+b) ≠ 1) (z : l-(a+b) ≠ 1) :
    ∀ᶠ y in atTop, (experiment h g a b y).complete := by
  have w := (complete_iff h g u v d e).mpr ⟨x,z⟩
  exact ((direct h d (by omega)).nonzero w.1).and
    (((indirect h d u v).nonzero w.2.1).and
      (((direct g (d.trans e.le) (by omega)).nonzero w.2.2.1).and
      ((indirect g (d.trans e.le) u v).nonzero w.2.2.2)))

def reference (h : k ≤ N) (g : l ≤ N) (a b : ℕ) := far h (a+b) * farPair g a b

theorem leading :
    Expansion (fun y => (experiment h g a b y).x * (experiment h g a b y).w)
        (reference h g a b) (changeAt N k (a+b) + (changeAt N l a + changeAt N (l-a) b)) ∧
    Expansion (fun y => (experiment h g a b y).y * (experiment h g a b y).z)
        (reference h g a b) ((changeAt N k a + changeAt N (k-a) b) + changeAt N l (a+b)) := by
  refine ⟨(direct h d (by omega)).mul (indirect g (d.trans e.le) u v),?_⟩
  rw [reference,balances h g u v d e]
  exact (indirect h d u v).mul (direct g (d.trans e.le) (by omega))

theorem determinant :
    Tendsto (fun y : ℝ => (y:ℂ)^2 * (experiment h g a b y).det) atTop
      (𝓝 ((gap N k l a b:ℂ) * reference h g a b)) := by
  obtain ⟨r,t⟩ := leading h g u v d e
  rw [← signed_gap N u v (by omega) e]
  exact difference r t

theorem valid_reference (x : k-(a+b) ≠ 1) (z : l-(a+b) ≠ 1) :
    reference h g a b ≠ 0 := by
  have w := (complete_iff h g u v d e).mpr ⟨x,z⟩
  exact mul_ne_zero w.1 w.2.2.2

theorem ratio (x : k-(a+b) ≠ 1) (z : l-(a+b) ≠ 1) :
    Expansion (fun y => (experiment h g a b y).ratio) 1 (gap N k l a b) := by
  obtain ⟨r,t⟩ := leading h g u v d e
  rw [← signed_gap N u v (by omega) e]
  exact quotient r t (valid_reference h g u v d e x z)

end
end Theory.Giant.Sea.Height
