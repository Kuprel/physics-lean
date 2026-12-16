import FromAxioms.GapResponse
import FromAxioms.ActionSeries
import FromAxioms.FrameDetector

/-!
# A local expansion from gapped quadratic fields

The field equation determines the response. The local vertices describe
a finite set of sources and linear readouts. Each step of the inverse
adds two derivatives. We group all contributions to a word before
testing the leading sectors. Distinct sources may interfere.
-/
namespace FromAxioms.MassiveExpansion
open FiniteGap ActionBasis ActionSeries
noncomputable section

def descendant (w : Word) (n : ℕ) : Word := {w with deriv := w.deriv + 2*n}

theorem grade (w : Word) (n : ℕ) (t s : ℝ) :
    weight t s (descendant w n) = weight t s w * ((t*s)^2)^n := by
  have hd : dim (descendant w n) = dim w + 2*n := by
    simp only [dim,twice,descendant]
    omega
  have he : derivatives (descendant w n) = derivatives w + 2*n := by
    simp only [derivatives,descendant]
    omega
  simp only [weight,hd,he,pow_add,← pow_mul,mul_pow]
  ring

section Grouping
variable {α : Type*} (k : α → Word) (f : α → ℂ)

def group (w : Word) := ∑' p : {p // k p = w}, f p.val

theorem grouped (hf : Summable f) : Summable (group k f) :=
  ((Equiv.sigmaFiberEquiv k).summable_iff.mpr hf).sigma

theorem occurs (w : Word) (hw : group k f w ≠ 0) : ∃ p, k p = w := by
  by_contra! hn
  apply hw
  have : IsEmpty {p // k p = w} := ⟨fun p => hn _ p.property⟩
  simp [group]

variable {t s : ℝ}

theorem weighted (hf : Summable f) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Summable (fun p => weight t s (k p) • f p) := by
  apply Summable.of_norm_bounded hf.norm
  intro p
  have ht' := ht.1
  have hs' := hs.1
  rw [norm_smul,weight,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (pow_le_one₀ ht.1 ht.2) (by positivity) (pow_le_one₀ hs.1 hs.2))

theorem regroup (hf : Summable f) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∑' w, weight t s w • group k f w = ∑' p, weight t s (k p) • f p := by
  have h := (Equiv.sigmaFiberEquiv k).summable_iff.mpr hf
  have g := (Equiv.sigmaFiberEquiv k).summable_iff.mpr (weighted k f hf ht hs)
  rw [← (Equiv.sigmaFiberEquiv k).tsum_eq (fun p => weight t s (k p) • f p)]
  change _ = ∑' p, ((fun p => weight t s (k p) • f p) ∘ Equiv.sigmaFiberEquiv k) p
  rw [g.tsum_sigma]
  apply tsum_congr
  intro w
  have hh : Summable (fun p : {p // k p = w} => f p.val) := h.sigma_factor w
  rw [group,← hh.tsum_const_smul]
  apply tsum_congr
  intro p
  change _ = weight t s (k p.val) • f p.val
  rw [p.property]

end Grouping

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G : Gap E) [G.Regular]

structure Sources (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  vertex : ι → Word
  source : ι → E
  readout : ι → E →L[ℝ] ℂ

variable (R : Sources ι E)

def label (p : ι × ℕ) := descendant (R.vertex p.1) p.2
def amplitude (p : ι × ℕ) := R.readout p.1 (G.term (R.source p.1) p.2)
def coefficients := group (label R) (amplitude G R)

variable [Fintype ι]

theorem summable : Summable (amplitude G R) := by
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun i => ?_,(hasSum_fintype _).summable⟩
  have h := G.converges (R.source i) (z := 1) ⟨zero_le_one,le_rfl⟩
  simpa [amplitude] using ((R.readout i).summable h).norm

theorem absolute : Summable (fun w => ‖coefficients G R w‖) :=
  (grouped (label R) _ (summable G R)).norm

/-- The physical readout takes the field values themselves as arguments. -/
def measure (t s : ℝ) (y : ι → E) :=
  ∑ i, weight t s (R.vertex i) • R.readout i (y i)

theorem range {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : (t*s)^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (mul_nonneg ht.1 hs.1) (mul_le_one₀ ht.2 hs.1 hs.2)⟩

theorem expanded {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (y : ι → E)
    (hy : ∀ i, G.solves (R.source i) ((t*s)^2) (y i)) :
    ∑' w, weight t s w • coefficients G R w = measure R t s y := by
  have hf := summable G R
  rw [coefficients,regroup _ _ hf ht hs,(weighted _ _ hf ht hs).tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hz := range ht hs
  have hc := G.converges (R.source i) hz
  rw [G.unique _ hz (hy i) (G.equation _ hz),Gap.response,(R.readout i).map_tsum hc,
    ← ((R.readout i).summable hc).tsum_const_smul]
  apply tsum_congr
  intro n
  simp only [label,amplitude,grade,mul_smul,map_smul]

/-- Local source conditions are tested only on the finitely many original
vertices. Each derivative in the expansion needs a field to act on. -/
def allowed (q r : ℝ) (w : Word) :=
  0 < w.left.length + w.right.length + w.phi + w.dual + w.strength + w.curvature ∧
  ActionCovariance.balanced w ∧ ActionCovariance.strength w ∧
  ∀ θ, ChiralMeasure.rotation (charge q r w) θ = 1

variable {q r : ℝ}

theorem allowed_descendant {w : Word} (h : allowed q r w) (n : ℕ) :
    allowed q r (descendant w n) := by
  obtain ⟨ha,hb,hf,hq⟩ := h
  refine ⟨ha,(ActionCovariance.balanced_iff _).mpr ?_,?_,hq⟩
  · have hs := (ActionCovariance.balanced_iff _).mp hb
    simp only [slots,descendant,Nat.even_iff] at hs ⊢
    omega
  · intro f c d
    have hd : w.deriv = 0 := by simp only [descendant] at d; omega
    exact hf f c hd

theorem allowed_bar {w : Word} (h : allowed q r w) : allowed q r (bar w) := by
  obtain ⟨ha,hb,hf,hq⟩ := h
  refine ⟨?_,(ActionCovariance.balanced_iff _).mpr ?_,?_,fun θ => ?_⟩
  · simp only [bar]; omega
  · exact ((ActionCovariance.balanced_iff _).mp hb).symm
  · exact fun f c d l a => hf f c d a l
  · have hneg : charge q r (bar w) = -charge q r w := by
      simp only [charge,bar]; ring
    rw [hneg,← hq (-θ)]
    simp [ChiralMeasure.rotation]

/-- Include the Hermitian conjugate of each contribution. -/
def action (w : Word) := coefficients G R w + star (coefficients G R (bar w))

omit [Fintype ι] in
theorem conjugate (w : Word) : action G R (bar w) = star (action G R w) := by
  simp [action,bar,add_comm]

omit [Fintype ι] in
theorem invariant (h : ∀ i, allowed q r (R.vertex i)) :
    symmetric (action G R) q r := by
  have ok (w : Word) (hw : coefficients G R w ≠ 0) : allowed q r w := by
    obtain ⟨p,rfl⟩ := occurs _ _ w hw
    exact allowed_descendant (h p.1) p.2
  have valid (w : Word) (hw : action G R w ≠ 0) : allowed q r w := by
    by_cases hc : coefficients G R w = 0
    · have he : coefficients G R (bar w) ≠ 0 := by
        intro he
        simp [action,hc,he] at hw
      exact allowed_bar (ok _ he)
    · exact ok w hc
  refine ⟨fun w hw => ⟨fun _ => (valid w hw).1,(valid w hw).2.1,
    (valid w hw).2.2.1⟩,fun θ w => ?_⟩
  by_cases hw : action G R w = 0
  · rw [hw,smul_zero]
  · rw [(valid w hw).2.2.2 θ,one_smul]

def reverseWord : Equiv.Perm Word := Function.Involutive.toPerm bar (fun _ => rfl)

theorem integrable_action : Summable (fun w => ‖action G R w‖) := by
  have h := (absolute G R).of_norm
  exact (h.add (reverseWord.summable_iff.mpr h).star).norm

def observable (t s : ℝ) (y : ι → E) :=
  measure R t s y + star (measure R t s y)

theorem exact_action {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (y : ι → E)
    (hy : ∀ i, G.solves (R.source i) ((t*s)^2) (y i)) :
    ∑' w, weight t s w • action G R w = observable R t s y := by
  have h := weighted id (coefficients G R) (absolute G R).of_norm ht hs
  have hh (w : Word) : weight t s (bar w) = weight t s w := by
    have dimEq : dim (bar w) = dim w := by
      simp only [dim,twice,bar]
      omega
    rw [weight,weight,dimEq]
    rfl
  rw [observable,← expanded G R ht hs y hy,tsum_star,
    ← reverseWord.tsum_eq (fun w => star (weight t s w • coefficients G R w))]
  have hx : Summable (fun w => weight t s w • coefficients G R w) := h
  have hy' : Summable (fun w => star (weight t s (bar w) • coefficients G R (bar w))) :=
    reverseWord.summable_iff.mpr hx.star
  have rev (w : Word) : reverseWord w = bar w := rfl
  simp only [rev]
  rw [← hx.tsum_add hy']
  apply tsum_congr
  intro w
  rw [action,smul_add,hh,star_smul,star_trivial (weight t s w)]

open Charges ChargeTests TransitionMeter ModelOperations FrameDetector

/-- The law simultaneously supplies a solution to the coupled equations,
identifies the supported leading terms, and bounds the physical error. -/
def law :=
  (∀ w, action G R w ≠ 0 → (low w ↔ w ∈ basis)) ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
    (∃! y : ι → E, ∀ i, G.solves (R.source i) ((t*s)^2) (y i)) ∧
    ∀ y : ι → E, (∀ i, G.solves (R.source i) ((t*s)^2) (y i)) →
      ‖observable R t s y - five (retained (action G R)) (scaled t s (fun _ z => z))‖ ≤
        (t^5 + s^3) * ∑' w, ‖action G R w‖

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {O : Operations W} (D : Meter O)

theorem effective_of_flux {m : ℕ} (hm : 0 < m)
    (h₀ : FluxPump.admits (copies m (family q r)) 0 0)
    (h₁ : FluxPump.admits (copies m (family q r)) 0 1)
    (h : ∀ i, allowed q r (R.vertex i)) : law G R := by
  have result := ActionSeries.leading_gravity_matter_action (action G R) hm
    h₀ h₁ (invariant G R h)
    (fun _ z => z) (fun _ => rfl) (fun w _ => conjugate G R w) (integrable_action G R)
  refine ⟨result.1,fun t ht s hs => ⟨?_,fun y hy => ?_⟩⟩
  · have hz := range ht hs
    have ex (i : ι) := G.eliminate (R.source i) hz
    choose y hy using fun i => (ex i).exists
    exact ⟨y,hy,fun y' hy' => funext fun i => (ex i).unique (hy' i) (hy i)⟩
  · rw [← exact_action G R ht hs y hy]
    exact result.2 t ht s hs

theorem effective {m : ℕ} (hm : 0 < m)
    (h₀ : probe D (copies m (family q r)) 0)
    (h₁ : probe D (copies m (family q r)) 1)
    (h : ∀ i, allowed q r (R.vertex i)) : law G R :=
  effective_of_flux G R hm ((gauss D _ _).mp h₀) ((gauss D _ _).mp h₁) h

/-- MapID leading-gravity-matter-action. No masses, gap, inverse,
series coefficients, analytic expansion, or infinite family of
symmetry checks are supplied. The low modes in the kernel remain. -/
theorem leading_gravity_matter_action [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) (hv : Stable B)
    (A : Sources ι (Massive B)) {m : ℕ} (hm : 0 < m)
    (h₀ : probe D (copies m (family q r)) 0)
    (h₁ : probe D (copies m (family q r)) 1)
    (h : ∀ i, allowed q r (A.vertex i)) : law (FiniteGap.sector B hv) A :=
  effective _ _ D hm h₀ h₁ h

end
end FromAxioms.MassiveExpansion
