import FromAxioms.MixedTree
import FromAxioms.FieldProducts
import FromAxioms.SmoothExcitation

/-!
# A connected fourth moment across the reflection plane

A smooth source on the positive half-plane and its reflection have
an overlap bounded below independently of weak coupling. Use the
mixed tree estimate before taking the joint limit. The resulting
connected amplitude persists on an interval of real relative times.
Only one common time translation of the three insertions is used.
-/
namespace FromAxioms.ConnectedBoundary
open QuarticLattice BulkDistribution BulkState MixedTree
open PlaneReflection (reflect)
open SmoothExcitation (source slab)
open SmearFourth (Weak)
open PolynomialComparison (X)
open BulkCorrelations (Sample)
open Filter Topology Finset
noncomputable section
variable {t : ℝ} (ht : Weak t)

def M := 1 + max (16*size source) (16*size (reflect source))

theorem pos : 0 < M := by
  have := size_pos source
  have := size_pos (reflect source)
  unfold M
  positivity

theorem source_nn (z : Plane) : 0 ≤ source z := by
  rw [SmoothExcitation.profile]
  exact mul_nonneg SmoothProbe.bump.nonneg SmoothProbe.bump.nonneg

theorem sample {n : ℕ} {f : Test} (h : ∀ z, 0 ≤ f z) (u : 16*size f ≤ M) :
    Sample M (coeff f : Site n → ℝ) := by
  have e : (coeff f : Site n → ℝ) = part f := by
    ext i
    exact (max_eq_left (mul_nonneg (sq_nonneg _) (h (point i)))).symm
  rw [e]
  exact TransferDecay.enlarge (samplePart f n) u

theorem front (n : ℕ) : Sample M (coeff source : Site n → ℝ) :=
  sample source_nn ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))

theorem behind (n : ℕ) : Sample M (coeff (reflect source) : Site n → ℝ) :=
  sample (fun z => source_nn (PlaneReflection.θ z))
    ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))

abbrev limit := SchwingerLimit.along QuarticTori.sizes

theorem pair (f g : Test) :
    Tendsto (fun n : ℕ => cross (n := n) t (coeff f) (coeff g))
      limit (𝓝 (state ht (Φ ht f * Φ ht g))) := by
  refine (BulkState.tendsto ht _).congr fun n => ?_
  rw [← second ht.1.le]
  change SmearFourth.E t (fun z => (BulkDistribution.smear ht f).val n z * (BulkDistribution.smear ht g).val n z) = _
  simp_rw [BulkDistribution.read]

def cumulant (f g : Test) := state ht (Φ ht g * Φ ht f ^ 3) -
  3 * state ht (Φ ht g * Φ ht f) * state ht (Φ ht f * Φ ht f)

theorem convergence (f g : Test) :
    Tendsto (fun n : ℕ => connected (n := n) t (coeff f) (coeff g))
      limit (𝓝 (cumulant ht f g)) := by
  refine ((BulkState.tendsto ht (Φ ht g * Φ ht f ^ 3)).sub
    (((pair ht g f).const_mul 3).mul (pair ht f f))).congr fun n => ?_
  apply congrArg (· - 3 * cross (n := n) t (coeff g) (coeff f) * cross (n := n) t (coeff f) (coeff f))
  change SmearFourth.E t (fun z => (BulkDistribution.smear ht g).val n z *
    (BulkDistribution.smear ht f).val n z ^ 3) = _
  simp_rw [BulkDistribution.read]

theorem strict :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      cumulant ht source (reflect source) < 0 := by
  obtain ⟨ρ,r,h⟩ := SmoothExcitation.uniform
  obtain ⟨δ,d,b⟩ := SmearFourth.interval
  have m := pos
  let L := (M + M*(M+M) + 1)/ρ
  let C := 2*L*(M*L^6)
  have p : 0 < L := by unfold L; positivity
  have u : 0 < C := by unfold C; positivity
  refine ⟨min δ (12/(|C*loss M|+1)),by positivity,?_⟩
  rintro t ⟨v,w⟩
  obtain ⟨s,k⟩ := le_min_iff.mp w
  let ht := b t ⟨v,s⟩
  have small : C*loss M*t ≤ 12 := by
    have q := mul_le_mul_of_nonneg_right (le_abs_self (C * loss M)) v.le
    linarith only [q,v,(le_div_iff₀ (by positivity)).mp k]
  have lb : M + M*(M+M) + 1 < 2*L*state ht (Φ ht (reflect source)*Φ ht source) := by
    have a := h ht
    rw [PlaneReflection.covariance] at a
    have e : L*ρ = M + M*(M+M) + 1 := div_mul_cancel₀ _ r.ne'
    linarith only [mul_le_mul_of_nonneg_left a p.le,e,mul_pos p r]
  refine ⟨ht,lt_of_mul_lt_mul_left ?_ u.le⟩
  rw [mul_zero]
  refine lt_of_le_of_lt ?_ (show -12*t < 0 by linarith only [v])
  apply le_of_tendsto ((convergence ht source (reflect source)).const_mul C)
  filter_upwards [((pair ht (reflect source) source).const_mul (2*L)).eventually
    (lt_mem_nhds lb)] with n hn
  have a := MixedTree.lower ht (front n) (behind n) p
    (le_of_lt (show M + M*(M+M) + 1 < 2*L*cross (n := n) t
      (coeff source) (coeff (reflect source)) by rw [MixedTree.symm v.le]; exact hn))
  have y := mul_le_mul_of_nonneg_left (MixedTree.error ht (front n) (behind n)) u.le
  change 1 ≤ C * _ at a
  change C * connected (n := n) t (coeff source) (coeff (reflect source)) ≤ -12*t
  linarith only [y,mul_le_mul_of_nonneg_left a v.le,mul_le_mul_of_nonneg_right small v.le]

open FieldProducts ScalarTransfer
open scoped InnerProductSpace

def packet (k : ℕ) : Packet := ⟨k,fun _ => source,fun _ => slab⟩

variable {ht} (A : Model ht)

def cubic : ScalarHamiltonian.K A :=
  ket A (packet 3) - ((3 * state ht (Φ ht source * Φ ht source) : ℝ) : ℂ) • ket A (packet 1)

theorem moment (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ⟪ket A (packet 1),(ScalarHamiltonian.flow A).T s (ket A (packet k))⟫_ℂ =
      (state ht (Φ ht (reflect source) *
        Φ ht (BulkTransport.translate (s,0) source) ^ k) : ℂ) := by
  rw [FieldProducts.matrix A _ _ hs]
  change (state ht ((∏ _ : Fin 1, Φ ht (reflect source)) *
    (∏ _ : Fin k, Φ ht (BulkTransport.translate (s,0) source))) : ℂ) = _
  simp only [prod_const,card_univ,Fintype.card_fin,pow_one]

theorem euclidean {s : ℝ} (hs : 0 ≤ s) :
    ⟪ket A (packet 1),(ScalarHamiltonian.flow A).T s (cubic A)⟫_ℂ =
      (cumulant ht (BulkTransport.translate (s,0) source) (reflect source) : ℂ) := by
  have u : state ht (Φ ht (BulkTransport.translate (s,0) source) *
      Φ ht (BulkTransport.translate (s,0) source)) =
      state ht (Φ ht source * Φ ht source) := by
    simpa only [prod_const,card_univ,Fintype.card_fin,sq] using
      BulkTransport.invariant ht (univ : Finset (Fin 2)) (fun _ => source) (s,0)
  have scale (x y : ScalarHamiltonian.K A) (r : ℂ) :
      ⟪x,r • y⟫_ℂ = r * ⟪x,y⟫_ℂ := inner_smul_right x y r
  rw [cubic,map_sub,map_smul,inner_sub_right,scale,moment A 3 hs,
    moment A 1 hs,pow_one,cumulant,u]
  push_cast
  ring

def amplitude := ScalarBoundary.W A (ket A (packet 1)) (cubic A)

theorem imaginary {s : ℝ} (hs : 0 ≤ s) :
    amplitude A (-(s:ℂ)*Complex.I) =
      (cumulant ht (BulkTransport.translate (s,0) source) (reflect source) : ℂ) := by
  rw [amplitude,ScalarBoundary.W,HeatBoundary.imaginary,euclidean A hs]

theorem origin : amplitude A 0 = (cumulant ht source (reflect source) : ℂ) := by
  have h : BulkTransport.translate (0,0) source = source := by
    ext z
    exact congrArg source (sub_zero z)
  simpa only [h,Complex.ofReal_zero,neg_zero,zero_mul] using imaginary A (s := 0) le_rfl

/-- The connected combination across the plane is a matrix element of
the same scalar Hamiltonian. Its real part remains strictly negative near
zero real time, and the Schwinger cumulant is strictly negative also
at small positive Euclidean separations. -/
theorem continuation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc 0 ε, ∃ ht : Weak t,
      let A := build ht
      DifferentiableOn ℂ (amplitude A) HeatBoundary.lower ∧ Continuous (amplitude A) ∧
      (∀ s : ℝ, 0 ≤ s → amplitude A (-(s:ℂ)*Complex.I) =
        (cumulant ht (BulkTransport.translate (s,0) source) (reflect source) : ℂ)) ∧
      (∀ᶠ s : ℝ in 𝓝[>] 0,
        cumulant ht (BulkTransport.translate (s,0) source) (reflect source) < 0) ∧
      (∀ r : ℝ, Tendsto (fun s : ℝ => amplitude A (r-s*Complex.I)) (𝓝[>] 0)
        (𝓝 ⟪ket A (packet 1),(ScalarHamiltonian.realTime A).U r (cubic A)⟫_ℂ)) ∧
      ∀ᶠ r : ℝ in 𝓝 0,
        (⟪ket A (packet 1),(ScalarHamiltonian.realTime A).U r (cubic A)⟫_ℂ).re < 0 := by
  obtain ⟨ε,p,h⟩ := strict
  refine ⟨ε,p,fun t a => ?_⟩
  obtain ⟨ht,q⟩ := h t a
  let A := build ht
  have c : Continuous (amplitude A) := HeatBoundary.continuous _ _ _ _
  have v : (amplitude A 0).re < 0 := by rw [origin]; exact q
  have e := ((Complex.continuous_re.comp c).tendsto 0).eventually (gt_mem_nhds v)
  refine ⟨ht,ScalarBoundary.analytic A _ _,c,fun _ hs => imaginary A hs,?_,
    ScalarBoundary.boundary A _ _,?_⟩
  · have u : Tendsto (fun s : ℝ => -(s:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 0) := by
      have w : Continuous (fun s : ℝ => -(s:ℂ)*Complex.I) := by fun_prop
      simpa using (w.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [u.eventually e,self_mem_nhdsWithin] with s b hs
    change (amplitude A (-(s:ℂ)*Complex.I)).re < 0 at b
    rw [imaginary A (le_of_lt hs)] at b
    exact b
  have u : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [u.eventually e] with r b
  change (amplitude A r).re < 0 at b
  rw [amplitude,ScalarBoundary.W,HeatBoundary.time] at b
  exact b

end
end FromAxioms.ConnectedBoundary
