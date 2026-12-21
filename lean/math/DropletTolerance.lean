import math.DropletDichotomy

/-!
# Relative errors with an unknown gain for each order

The law must reproduce a two-sided relative interval for each
target. At zero tolerance this is the original moment problem.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

/-- The first argument is the value predicted by a positive measure. -/
def within (δ x y : ℝ) : Prop := (1-δ)*y ≤ x ∧ x ≤ (1+δ)*y

def estimated (μ : Measure ℝ) (g : ℕ → ℝ) (N k q : ℕ) :=
  g q * (moment μ (N-k+q) / moment μ (N-k))

def compatible (N : ℕ) (s : Finset (ℕ × ℕ)) (δ : ℝ) :=
  ∃ (μ : Measure ℝ) (g : ℕ → ℝ), Law μ ∧ (∀ q, 0 < g q) ∧
    ∀ z ∈ s, within δ (estimated μ g N z.1 z.2) (target N z.1 z.2)

variable {δ ε x y a b : ℝ} {N : ℕ} {s : Finset (ℕ × ℕ)}

theorem within.mono (h : within δ x y) (p : 0 ≤ y) (e : δ ≤ ε) : within ε x y :=
  ⟨(mul_le_mul_of_nonneg_right (by linarith only [e] : 1-ε ≤ 1-δ) p).trans h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [e] : 1+δ ≤ 1+ε) p)⟩

theorem within.scale (h : within δ x y) (p : 0 ≤ b) : within δ (b*x) (b*y) := by
  constructor <;> rw [mul_left_comm]
  · exact mul_le_mul_of_nonneg_left h.1 p
  exact mul_le_mul_of_nonneg_left h.2 p

theorem compatible.mono (h : compatible N s δ) (a : allowed N s) (e : δ ≤ ε) :
    compatible N s ε := by
  obtain ⟨μ,g,l,p,r⟩ := h
  refine ⟨μ,g,l,p,fun z hz => ?_⟩
  obtain ⟨u,v,w,k⟩ := a z hz
  exact (r z hz).mono (target_pos u v w k).le e

theorem compatible_zero : compatible N s 0 ↔ fits N s := by
  constructor
  · rintro ⟨μ,g,l,p,r⟩
    refine ⟨μ,g,l.support,fun i => ⟨l.finite i,l.pos i⟩,p,fun z h => ?_⟩
    have a := r z h
    simp only [within,sub_zero,one_mul,add_zero] at a
    exact le_antisymm a.2 a.1
  rintro ⟨μ,g,l,f,p,r⟩
  refine ⟨μ,g,⟨l,fun i => (f i).1,fun i => (f i).2⟩,p,fun z h => ?_⟩
  simp [within,estimated,target,r z h]

theorem within.normalize {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y)
    (h : within δ (a * (x/u)) (y/v)) : within δ (a * (x/y)) (u/v) := by
  have p := h.scale (div_pos hu hy).le
  rwa [show u/y*(a*(x/u)) = a*(x/y) by field_simp,
    show u/y*(y/v) = u/v by field_simp] at p

end
end Theory.Droplet.MomentFit
