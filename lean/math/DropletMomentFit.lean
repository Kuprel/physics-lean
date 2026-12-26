import math.HolographyBenchmarks
import math.DropletVacancyPositive

/-!
# Positive radial laws for projected vacancies

The column in the measurement problem is the translated ladder weight.
We use ordinary finite positive measures, with all moments finite and
strictly positive. Finite atomic formulas therefore give actual fits,
including when only some ratios are specified.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

variable {N k q i j : ℕ} {s : Finset (ℕ × ℕ)}

theorem column_eq (h : k ≤ N) : column N k = Vacancy.weight N k := by
  rw [Vacancy.formula h]
  simp only [column, Vacancy.term, mul_div_assoc]

theorem positive (h : k ≤ N) (n : k ≠ 1) : 0 < column N k := by
  rw [column_eq h]
  exact Vacancy.weight_positive h n

def target (N k q : ℕ) := column N (k-q) / column N k

theorem target_pos (a : 2 ≤ q) (b : q ≤ k) (c : k ≤ N) (d : k-q ≠ 1) :
    0 < target N k q := div_pos (positive (by omega) d) (positive c (by omega))

structure Law (μ : Measure ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  finite : ∀ j : ℕ, Integrable (fun x => x^j) μ
  pos : ∀ j, 0 < moment μ j

def Represents (m : ℕ → ℝ) := ∃ μ : Measure ℝ, Law μ ∧ ∀ j, moment μ j = m j

theorem atom {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Represents (fun j => a*x^j) := by
  let μ := ENNReal.ofReal a • Measure.dirac x
  have f (j : ℕ) : moment μ j = a*x^j := by
    simp [moment,μ,integral_smul_measure,ENNReal.toReal_ofReal ha.le]
  refine ⟨μ,⟨?_,?_,fun j => by rw [f]; positivity⟩,f⟩
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hx.le
  intro j
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem Represents.add {m n : ℕ → ℝ} (a : Represents m) (b : Represents n) :
    Represents (fun j => m j + n j) := by
  obtain ⟨μ,hμ,e⟩ := a
  obtain ⟨ν,hν,f⟩ := b
  have k (j : ℕ) : moment (μ+ν) j = m j + n j := by
    rw [← e,← f,moment,moment,moment,integral_add_measure (hμ.finite j) (hν.finite j)]
  refine ⟨μ+ν,⟨ae_add_measure_iff.mpr ⟨hμ.support,hν.support⟩,
    fun j => (hμ.finite j).add_measure (hν.finite j),?_⟩,k⟩
  intro j
  rw [k,← e,← f]
  exact add_pos (hμ.pos j) (hν.pos j)

theorem unit : Represents (fun _ => 1) := by
  simpa using (atom (a := 1) (x := 1) zero_lt_one zero_lt_one)

theorem realize {m : ℕ → ℝ} (a : Represents m) {g : ℕ → ℝ} (b : ∀ q, 0 < g q)
    (e : ∀ z ∈ s, g z.2 * (m (N-z.1+z.2) / m (N-z.1)) = target N z.1 z.2) :
    fits N s := by
  obtain ⟨μ,h,k⟩ := a
  refine ⟨μ,g,h.support,fun j => ⟨h.finite j,h.pos j⟩,b,fun z hz => ?_⟩
  rw [k,k]
  exact e z hz

theorem all_readings {m : ℕ → ℝ} (a : Represents m)
    (e : ∀ k ≤ N, k ≠ 1 → m (N-k) = column N k) (h : allowed N s) : fits N s := by
  refine realize a (g := fun _ => 1) (fun _ => zero_lt_one) ?_
  rintro ⟨k,q⟩ hz
  have u := h _ hz
  dsimp at u ⊢
  rw [one_mul,show N-k+q = N-(k-q) by omega,e _ (by omega) (by omega),
    e k (by omega) (by omega),target]

theorem gain_only (h : allowed N s) (inj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ))) :
    fits N s := by
  classical
  let P := fun q => ∃ z ∈ s, z.2 = q
  let g := fun q => if e : P q then target N e.choose.1 q else 1
  have f (z : ℕ × ℕ) (hz : z ∈ s) : g z.2 = target N z.1 z.2 := by
    have p : P z.2 := ⟨z,hz,rfl⟩
    have k := inj p.choose_spec.1 hz p.choose_spec.2
    simp only [g,dite_eq_left p,k]
  refine realize unit (g := g) ?_ (fun z hz => by simp [f z hz])
  intro q
  by_cases e : P q
  · obtain ⟨z,hz,rfl⟩ := e
    rw [f z hz]
    exact target_pos (h z hz).1 (h z hz).2.1 (h z hz).2.2.1 (h z hz).2.2.2
  simp [g,e]

theorem singleton (h : allowed N s) (l : s.card ≤ 1) : fits N s :=
  gain_only h (fun _ ha _ hb _ => Finset.card_le_one.mp l _ ha _ hb)

end
end Theory.Droplet.MomentFit
