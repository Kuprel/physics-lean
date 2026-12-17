import FromAxioms.LaboratorySpectra
import FromAxioms.InclusiveDecay

/-!
# Resolved weak vertices and neutral decay counts

The incoming and outgoing family amplitudes are independent complex
coordinates. The outgoing coordinate already belongs to the dual
space. Three choices of vertex select up, down and charged lepton.
The detector sums all ordered channels at a common resolution.
-/
namespace FromAxioms
noncomputable section
open Matrix SourceNode YukawaSpectrum GaugeMasses Filter Topology
open scoped ComplexOrder

namespace WeakReadings

abbrev Family := Fin 3 → ℂ
abbrev Vertex := Family →ₗ[ℂ] Family →ₗ[ℂ] ℂ
def basis (i : Fin 3) : Family := Pi.single i 1
def table (F : Vertex) : Mat 3 := Matrix.of (fun i j => F (basis i) (basis j))

theorem expansion (x : Family) : ∑ i, x i • basis i = x := by
  funext i
  simp [basis,Finset.sum_apply,Pi.single_apply]

theorem matrix (F : Vertex) (x y : Family) : F x y = x ⬝ᵥ (table F *ᵥ y) := by
  conv_lhs => rw [← expansion x,← expansion y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    dotProduct,mulVec,table,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def strength (Y : Mat 3) (i : Fin 3) :=
  (posSemidef_conjTranspose_mul_self Y).isHermitian.eigenvalues i

/-- Each pair of squared gains is separated by some threshold. -/
def resolved (Y : Mat 3) : Prop :=
  ∀ i j, i ≠ j → ∃ t : ℝ, (strength Y i < t ∧ t < strength Y j) ∨
    (strength Y j < t ∧ t < strength Y i)

theorem distinct {Y : Mat 3} (h : resolved Y) {v : ℝ} (hv : 0 < v) :
    Function.Injective (mass v Y) := by
  apply (LaboratorySpectra.distinct_iff Y hv).mpr
  intro i j eq
  by_contra ne
  have sq (k) : (singular Y k)^2 = strength Y k :=
    Real.sq_sqrt ((posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg k)
  have e : strength Y i = strength Y j := by rw [← sq,← sq,eq]
  obtain ⟨t,left|right⟩ := h i j ne
  · exact (ne_of_lt (left.1.trans left.2)) e
  · exact (ne_of_lt (right.1.trans right.2)) e.symm

end WeakReadings
open WeakReadings

structure SourceNode.A19.doublet (vac : WeakDoublet.Vec) (weak hyper : ℝ → ℝ)
    (F : Fin 3 → Vertex) : Prop where
  charged : vac 0 = 0
  phase : ∃ u : ℝ, 0 < u ∧ vac 1 = u
  orientation : 0 < weak 1
  weakGain : ∀ r, weak r = weak 1 * r
  hyperGain : ∀ r, hyper r = hyper 1 * r
  quarks : ∀ k : Fin 3, k ≠ 2 → resolved (table (F k))

namespace WeakReadings

theorem electroweak_parameters {vac : WeakDoublet.Vec} {w b : ℝ → ℝ} {F : Fin 3 → Vertex}
    (h : A19.doublet vac w b F) :
    ∃ (v g g' : ℝ) (Y : Fin 3 → Mat 3), 0 < v ∧ 0 < g ∧
      vac = WeakDoublet.vacuum ((v/Real.sqrt 2 : ℝ) : ℂ) ∧
      (∀ r, w r = g*r) ∧ (∀ r, b r = g'*r) ∧
      (∀ k x y, F k x y = x ⬝ᵥ (Y k *ᵥ y)) ∧
      Function.Injective (mass v (Y 0)) ∧ Function.Injective (mass v (Y 1)) ∧
      ∃ (u : BasisPair (Y 0)) (d : BasisPair (Y 1)), (mixing u d)ᴴ * mixing u d = 1 := by
  obtain ⟨a,ha,read⟩ := h.phase
  let v := a * Real.sqrt 2
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨u⟩ := svd (table (F 0))
  obtain ⟨d⟩ := svd (table (F 1))
  refine ⟨v,w 1,b 1,fun k => table (F k),hv,h.orientation,?_,h.weakGain,h.hyperGain,
    fun k => matrix (F k),distinct (h.quarks 0 (by decide)) hv,
    distinct (h.quarks 1 (by decide)) hv,u,d,(YukawaSpectrum.currents u d).2.2.2⟩
  have e : v/Real.sqrt 2 = a := mul_div_cancel_right₀ _ (by positivity)
  rw [e]
  funext i
  fin_cases i <;> simp [WeakDoublet.vacuum,h.charged,read]

theorem gauge_masses {vac : WeakDoublet.Vec} {w b : ℝ → ℝ} {F : Fin 3 → Vertex}
    (h : A19.doublet vac w b F) :
    ∃ v g g' : ℝ, 0 < v ∧ 0 < g ∧
      vac = WeakDoublet.vacuum ((v / Real.sqrt 2 : ℝ) : ℂ) ∧
      (∀ r, w r = g*r) ∧ (∀ r, b r = g'*r) ∧
      ∀ x y z a, term g g' v x y (w3 g g' z a) (hyper g g' z a) =
        (mW g v ^ 2 * (x^2 + y^2) + mZ g g' v ^ 2 * z^2) / 2 := by
  obtain ⟨v,g,g',_,hv,hg,read,wg,bg,_⟩ := electroweak_parameters h
  exact ⟨v,g,g',hv,hg,read,wg,bg,mass_terms hg g' v⟩

open NeutralDecay InvisibleMixing

abbrev Direction := ℝ → ℝ → ℝ → Fin 3 → ℝ
def onShell (d : Direction) : Prop :=
  ∀ u φ r, r^2 = d u φ r 0 ^ 2 + d u φ r 1 ^ 2 + d u φ r 2 ^ 2

/-- Equal sampling of the three polarization settings, with
the two momenta opposite in the rest frame. -/
def spin (c r : ℝ) (p : Fin 3 → ℝ) :=
  c^2 * (spinSum (density r (p 0) (p 1) (p 2))
    (density r (-p 0) (-p 1) (-p 2))).re / 3

def events (M c ε : ℝ) (d : Direction) :=
  (∫ u : ℝ in (-1)..1, ∫ φ : ℝ in 0..(2*Real.pi),
    ∫ r in ((M-ε)/2)..((M+ε)/2), spin c r (d u φ r)) /
      (2*M*(2*Real.pi)^2*4*(2*ε))

theorem isotropic {d : Direction} (h : onShell d) (M c ε : ℝ) :
    events M c ε d = window M c ε := by
  have eq (u φ r : ℝ) : spin c r (d u φ r) = averaged c r := by
    rw [spin,angular (h u φ r),average]
    simp [sq]
    ring
  simp only [events,eq,window]

variable {n : ℕ}

def amplitudes (T : Vec n →ₗ[ℂ] Vec n) : Mix n := toEuclideanLin.symm T

theorem unitary {T : Vec n →ₗ[ℂ] Vec n} (h : ∀ x, ‖T x‖ = ‖x‖) :
    (amplitudes T)ᴴ * amplitudes T = 1 :=
  unitary_matrix (⟨T,h⟩ : Vec n →ₗᵢ[ℂ] Vec n)

end WeakReadings
open NeutralDecay InvisibleMixing

/-- A common resolution and relativistic phase-space weights. Each
channel is read before the inclusive sum, with no condition on the
total rate. -/
structure SourceNode.A19.neutralPairs {n : ℕ} (s : Finset (Fin n)) (T : Vec n →ₗ[ℂ] Vec n)
    (M c : ℝ) (rate : ℝ → Fin n → Fin n → ℝ) : Prop where
  positive : 0 < M
  preserve : ∀ x, ‖T x‖ = ‖x‖
  counts : ∀ ε : ℝ, 0 < ε → ∀ i j, ∃ d : Direction, onShell d ∧
    rate ε i j = Complex.normSq (((amplitudes T)ᴴ * project s * amplitudes T) i j) * events M c ε d

namespace WeakReadings
variable {n : ℕ} {s : Finset (Fin n)} {T : Vec n →ₗ[ℂ] Vec n}
    {M c : ℝ} {rate : ℝ → Fin n → Fin n → ℝ}

theorem neutral_decay_model (h : A19.neutralPairs s T M c rate) :
    (amplitudes T)ᴴ * amplitudes T = 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ i j, rate ε i j =
      Complex.normSq (((amplitudes T)ᴴ * project s * amplitudes T) i j) * window M c ε := by
  refine ⟨unitary h.preserve,fun ε he i j => ?_⟩
  obtain ⟨d,hd,r⟩ := h.counts ε he i j
  rwa [isotropic hd] at r

theorem total_width (h : A19.neutralPairs s T M c rate) :
    Tendsto (fun ε => ∑ i, ∑ j, rate ε i j) (𝓝[>] 0) (𝓝 (s.card * width M c)) := by
  obtain ⟨hu,eq⟩ := neutral_decay_model h
  apply (InclusiveDecay.total_width s (amplitudes T) hu M c h.positive).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  simp only [eq ε he,InclusiveDecay.inclusive]

end WeakReadings
end
end FromAxioms
