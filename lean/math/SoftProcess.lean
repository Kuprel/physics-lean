import math.RegularLeg
import math.HardResponse

/-!
# From the first variation of the field equations to the soft response

The input is a joint perturbation of the external states, solving the
driven equations to first order in the strength z. The readout can depend
directly on z as well. No separation into emissions from distinct legs
is required in the experiment.
-/
namespace Theory.SoftShell
noncomputable section
open Forces QEDScattering HigherSpin TreePoles Emission Filter Topology
variable {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {u : ∀ i, X i} {j : ℕ} {e : V}

/-- The emitted carrier has spin j + 1. One polarization slot is
left open for the Ward identity. The other j act on the hard state
through the charge (j = 0) or momentum (j = 1) generator. -/
structure Process (u : ∀ i, X i) (j : ℕ) (e : V) where
  p : ι → Four
  q : Four
  m : ι → ℂ
  s : ι → ℝ
  g : ι → ℂ
  null : minkowski q q = 0
  shell : ∀ i, (minkowski (p i) (p i) : ℂ) + m i ^ 2 = 0
  sign : ∀ i, s i = 1 ∨ s i = -1
  away : ∀ i, minkowski (p i) q ≠ 0
  leg : ∀ i, Leg (X i) (p i) (s i • q) (u i) (g i * mink (vec (p i)) e ^ j) e
  hard : Hard u

namespace Process
variable (B : Process u j e)

def P (i : ι) := vec (B.p i)
def Q := vec B.q
def S (i : ι) : ℂ := B.s i
def w (i : ι) := B.S i * B.g i

theorem kin : Kinematics B.P B.Q B.S B.m where
  null := by simp [Q, dot, B.null]
  shell i := by rw [P, dot]; exact B.shell i
  sign i := by rcases B.sign i with h | h <;> simp [S, h]
  away i := by simp [P, Q, dot, B.away]

def operator (t : ℝ) (i : ι) := (B.leg i).D (t • B.s i • B.q)
def drive (t : ℝ) (i : ι) := (B.leg i).J (t • B.s i • B.q) e

/-- A signal is the measured first variation. The field residual has
zero derivative. The experiment may be nonlinear at higher orders. -/
def Signal (t : ℝ) (a : ℂ) : Prop :=
  ∃ (x : ℝ → ∀ i, X i) (y : ∀ i, X i), x 0 = u ∧ HasDerivAt x y 0 ∧
    (∀ i, HasDerivAt (fun z : ℝ => B.operator t i (x z i - u i) - z • B.drive t i) 0 0) ∧
    HasDerivAt (fun z => B.hard.read t (z, x z)) a 0

theorem first_order :
    ∀ᶠ t in 𝓝 0, ∀ a, B.Signal t a ↔
      ∃ y : ∀ i, X i, (∀ i, B.operator t i (y i) = B.drive t i) ∧
        a = B.hard.K t (1, y) := by
  filter_upwards [B.hard.linearizes] with t ht
  have field {x : ℝ → ∀ i, X i} {y : ∀ i, X i} (hx : HasDerivAt x y 0) (i : ι) :
      HasDerivAt (fun z : ℝ => B.operator t i (x z i - u i) - z • B.drive t i)
        (B.operator t i (y i) - B.drive t i) 0 := by
    have hd := ((B.operator t i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_pi.mp hx i).sub_const (u i))
    simpa only [one_smul] using! hd.sub ((hasDerivAt_id' (0 : ℝ)).smul_const (B.drive t i))
  intro a
  constructor
  · rintro ⟨x, y, h0, hx, h, ha⟩
    exact ⟨y, fun i => sub_eq_zero.mp ((field hx i).unique (h i)),
      ha.unique (ht.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk hx) (by simp [h0]))⟩
  · rintro ⟨y, hy, rfl⟩
    have hx : HasDerivAt (fun z : ℝ => u + z • y) y 0 := by
      simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add u
    refine ⟨_, y, by simp, hx, fun i => ?_,
      ht.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk hx) (by simp)⟩
    simpa only [hy i, sub_self] using field hx i

variable [∀ i, CompleteSpace (X i)]

/-- Any measured signal has the predicted value, whether or not one
postulates a projection on the space of external states. -/
theorem signal_value :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, B.Signal t a →
      a = B.hard.K t (1, fun i => t⁻¹ • (B.leg i).numerator t) := by
  have h := eventually_all.mpr (fun i => (B.leg i).rescale)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    B.first_order.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hf hp a ha
  obtain ⟨y,hy,rfl⟩ := (hf a).mp ha
  have eq : y = fun i => t⁻¹ • (B.leg i).numerator t := by
    funext i
    rw [← ht i _ (hy i), inv_smul_smul₀ (show 0 < t from hp).ne']
  rw [eq]

def Projected : Prop := ∀ i, (B.leg i).P * (B.leg i).P = (B.leg i).P

/-- With projections one can also construct a solution. -/
theorem solve (projected : B.Projected) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, B.Signal t a ↔
      a = B.hard.K t (1, fun i => t⁻¹ • (B.leg i).numerator t) := by
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, ∀ x : X i,
      B.operator t i x = B.drive t i ↔ t • x = (B.leg i).numerator t :=
    eventually_all.mpr fun i => (B.leg i).equation (projected i)
  filter_upwards [h.filter_mono (nhdsGT_le_nhdsNE _),
    B.first_order.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hf hp
  have hn := (show 0 < t from hp).ne'
  intro a
  rw [hf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have he : y = fun i => t⁻¹ • (B.leg i).numerator t := by
      funext i
      rw [← (ht i _).mp (hy i), inv_smul_smul₀ hn]
    rw [he]
  · intro ha
    exact ⟨_, fun i => (ht i _).mpr (smul_inv_smul₀ hn _), ha⟩

theorem unique (projected : B.Projected) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃! a, B.Signal t a := by
  filter_upwards [B.solve projected] with t ht
  exact ⟨_, (ht _).mpr rfl, fun a ha => (ht a).mp ha⟩

end Process
end
end Theory.SoftShell
