import FromAxioms.SchwingerData
import FromAxioms.Stone

/-!
# Time translation from the Euclidean distribution

Use test-space regularity for the usual Schwartz multipliers in the
energy at the split. No bounds on their Hilbert space realizations
are required. In particular the energy multiplier can be unbounded.
-/
namespace FromAxioms.SchwingerTime
open SchwingerData GramCompletion Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {V B P Q : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℂ B] [UniformSpace B]
variable (D : Data V B P Q)

def character (t E : ℝ) := exp ((-(t*E):ℝ) * I)

/-- Multiplier closure and differentiation in the test topology. -/
structure Regular where
  shift : ℝ → Module.End ℂ V
  H : V → V
  damp : ℝ → V → V
  time : ∀ t f p, D.eval (shift t f) p = character t (D.energy p) * D.eval f p
  imaginary : ∀ t : ℝ, 0 ≤ t → ∀ f p,
    D.eval (damp t f) p = (Real.exp (-t*D.energy p) : ℂ) * D.eval f p
  translate : ∀ t : ℝ, 0 ≤ t → ∀ f : D.words, damp t f.val ∈ D.words
  frequency : ∀ f p, D.eval (H f) p = D.energy p * D.eval f p
  root : ∀ ε : ℝ, 0 < ε → ∀ f, ∃ g, ∀ p,
    D.eval g p = (Real.sqrt (D.energy p + ε) : ℂ) * D.eval f p
  divide : ∀ f, ∃ g, ∀ p, D.eval g p = D.eval f p / (D.energy p + I)
  continuous : ∀ f, Continuous (fun t => shift t f)
  derivative : ∀ f, Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (shift t f - f)) (𝓝[≠] 0)
    (𝓝 (-I • H f))

namespace Regular
variable {D} (L : Regular D)

def action : Multiplicative ℝ →* Module.End ℂ V where
  toFun t := L.shift t.toAdd
  map_one' := by
    apply LinearMap.ext
    intro f
    apply D.distinguish
    funext p
    simp [L.time,character]
  map_mul' t u := by
    apply LinearMap.ext
    intro f
    apply D.distinguish
    funext p
    simp only [L.time,Module.End.mul_apply,show (t*u).toAdd = t.toAdd + u.toAdd from rfl,character]
    rw [← mul_assoc,← Complex.exp_add]
    push_cast
    ring_nf

theorem invariant (t : ℝ) (f g : V) :
    D.pair (L.shift t f) (L.shift t g) = D.pair f g := by
  apply D.determine
  funext q
  rw [D.sew,D.sew,L.time,L.time,D.shared,map_mul]
  have h (E : ℝ) : conj (character t E) * character t E = 1 := by
    rw [conj_mul',character,Complex.norm_exp_ofReal_mul_I]; simp
  linear_combination (conj (D.eval f (D.left q))*D.eval g (D.right q)) * h (D.energy (D.right q))

theorem vacuum (t : ℝ) : L.shift t D.empty.val = D.empty.val := by
  apply D.distinguish
  funext p
  rw [L.time]
  by_cases h : D.energy p = 0
  · simp [character,h]
  · simp [D.rest p h]

variable [IsUniformAddGroup B] [ContinuousConstSMul ℂ B] [IsTopologicalAddGroup V] (M : Model D.core)

theorem evolution : ∃ F : Stone.Flow M.F, ∀ t f, F.U t (M.j f) = M.j (L.shift t f) := by
  obtain ⟨U,hu⟩ := GramCompletion.extend M L.action (by
    intro t f
    change D.W (D.pair (L.shift t.toAdd f) (L.shift t.toAdd f)) = D.W (D.pair f f)
    rw [L.invariant])
  let A := fun t : ℝ => U (Multiplicative.ofAdd t)
  have hd (t : ℝ) (x y : M.F) : dist (A t x) (A t y) = dist x y := (A t).isometry.dist_eq x y
  have ha (t : ℝ) (f : V) : A t (M.j f) = M.j (L.shift t f) := hu (Multiplicative.ofAdd t) f
  have hc (f : V) : Continuous (fun t => A t (M.j f)) := by
    simp_rw [ha]
    exact (D.continuous_embedding M).comp (L.continuous f)
  have strong (x : M.F) : Continuous (fun t => A t x) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨f,hf⟩ := M.dense.exists_dist_lt x (by positivity : 0 < ε/3)
    filter_upwards [(Metric.continuousAt_iff'.mp (hc f).continuousAt) (ε/3) (by positivity)] with s hs
    have h := dist_triangle (A s x) (A s (M.j f)) (A t x)
    have k := dist_triangle (A s (M.j f)) (A t (M.j f)) (A t x)
    rw [hd] at h
    rw [hd,dist_comm (M.j f)] at k
    linarith
  refine ⟨⟨A,?_,?_,strong⟩,ha⟩
  · intro x
    change U 1 x = x
    rw [map_one]; rfl
  · intro t u x
    change U (Multiplicative.ofAdd t * Multiplicative.ofAdd u) x = _
    rw [map_mul]; rfl

end Regular
end
end FromAxioms.SchwingerTime
