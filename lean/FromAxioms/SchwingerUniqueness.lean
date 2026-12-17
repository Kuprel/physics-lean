import FromAxioms.SchwingerSmears

/-!
# Detecting multitime boundary distributions on every open set

For a holomorphic function of polynomial growth in a finite tube, vanishing
of the distributional boundary on any open set forces the function to
vanish identically. The tests can be compactly supported in an arbitrarily
small ball. The proof only needs the common-depth boundary limit.
-/
namespace FromAxioms.SchwingerUniqueness
open Filter Topology Metric Set MeasureTheory Complex
open HeatWords (domain)
open FiniteEdge (point Test slice dir)
open SchwartzEdge (pairing testDerivative)
open SchwingerSmears (move average)
open FiniteIdentity (Distribution)
open scoped SchwartzMap ContDiff
noncomputable section
variable {ι : Type} [Fintype ι]

structure Regular (W : (ι → ℂ) → ℂ) : Prop where
  analytic : DifferentiableOn ℂ W (domain ι)
  growth : ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ FiniteTube.Bound W d B

def Trace (W : (ι → ℂ) → ℂ) (L : Distribution ι) :=
  ∀ p : Test ι, Tendsto (pairing (slice W) p) (𝓝[>] 0) (𝓝 (L p))

variable {W : (ι → ℂ) → ℂ} {L : Distribution ι}

theorem boundary (h : Regular W) : ∃ L, Trace W L := by
  obtain ⟨d,B,b,g⟩ := h.growth
  exact FiniteEdge.boundary h.analytic b g

theorem tested (h : Regular W) (l : Trace W L) {x : ι → ℝ} {r : ℝ} (a : 0 < r)
    (e : ∀ p : Test ι, tsupport ⇑p ⊆ ball x (r+r) → L p = 0)
    (p : Test ι) (u : tsupport ⇑p ⊆ ball x r) :
    EqOn (average W p) (fun _ => 0) HeatBoundary.lower := by
  obtain ⟨d,B,b,g⟩ := h.growth
  have f := FiniteEdge.family h.analytic b g
  let D := testDerivative (dir : ι → ℝ)
  obtain ⟨C,c,k⟩ := SchwingerTrace.quadratic D.continuous (map_zero D)
    (SchwartzEdge.derivative f) (SchwartzEdge.control f)
  refine SchwingerPatch.vanishes (SchwingerSmears.analytic h.analytic p
    (SchwingerSmears.compact_ball u)) (c.comp (SchwingerSmears.move_cont p))
    (lt_min a zero_lt_one) ?_
  intro z hz m
  have j := SchwingerSmears.support u ((abs_re_le_norm z).trans_lt (lt_min_iff.mp hz).1)
  have i : tsupport ⇑(D (move z.re p)) ⊆ ball x (r+r) :=
    (SchwartzMap.tsupport_lineDerivOp_subset dir (move z.re p)).trans j
  have y : -z.im ≤ 1 := ((neg_le_abs _).trans (abs_im_le_norm z)).trans (lt_min_iff.mp hz).2.le
  have q := k (move z.re p) ((e _ j) ▸ l _) ((e _ i) ▸ l _) (-z.im) (neg_pos.mpr m) y
  rw [neg_sq] at q
  rw [SchwingerSmears.translate]
  exact q

theorem injective (h : Regular W) (l : Trace W L) {x : ι → ℝ} {r : ℝ} (a : 0 < r)
    (e : ∀ p : Test ι, tsupport ⇑p ⊆ ball x (r+r) → L p = 0) :
    EqOn W (fun _ => 0) (domain ι) := by
  let f := slice W 1
  have c : Continuous f :=
    h.analytic.continuousOn.comp_continuous (show Continuous (point (ι := ι) 1) by
      unfold point; fun_prop) (fun y => FiniteEdge.mem zero_lt_one y)
  have z : ∀ᵐ y ∂volume, y ∈ ball x r → f y = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (c.locallyIntegrable.locallyIntegrableOn _) ?_
    intro g d k w
    have m := k.comp_left Complex.ofReal_zero
    let p : Test ι := m.toSchwartzMap (Complex.ofRealCLM.contDiff.comp d)
    have u : tsupport ⇑p ⊆ ball x r := by
      apply Set.Subset.trans _ w
      apply closure_mono
      intro y hy
      exact fun q => hy (by change (g y : ℂ) = 0; rw [q,ofReal_zero])
    have q := tested h l a e p u (PacketUniqueness.below zero_lt_one)
    have j (y : ι → ℝ) :
        SchwingerSmears.line (PacketUniqueness.axis 1) y = point 1 y := by
      funext i
      rw [FiniteEdge.coords]
      change (y i:ℂ) + (-(1:ℂ)*I) = _
      simp [sub_eq_add_neg]
    unfold SchwingerSmears.average at q
    simp_rw [j] at q
    simp only [Complex.real_smul]
    exact q
  apply SchwingerPatch.real_ball h.analytic isOpen_ball ⟨x,mem_ball_self a⟩
  intro y hy
  change f y = 0
  by_contra n
  have p := (isOpen_ball.inter (isOpen_ne_fun c (continuous_const (y := (0:ℂ))))).measure_pos
    volume ⟨y,hy,n⟩
  have s : volume {y | ¬(y ∈ ball x r → f y = 0)} = 0 := ae_iff.mp z
  refine p.ne' (measure_mono_null ?_ s)
  intro u hu b
  exact hu.2 (b hu.1)

def FullSupport (L : Distribution ι) :=
  ∀ U : Set (ι → ℝ), IsOpen U → U.Nonempty →
    ∃ p : Test ι, HasCompactSupport ⇑p ∧ tsupport ⇑p ⊆ U ∧ L p ≠ 0

theorem full_support (h : Regular W) (l : Trace W L) {z : ι → ℂ} (v : z ∈ domain ι)
    (p : W z ≠ 0) : FullSupport L := by
  rintro U o ⟨x,u⟩
  obtain ⟨r,b,k⟩ := Metric.isOpen_iff.mp o _ u
  by_contra! bad
  apply p
  refine injective h l (x := x) (half_pos b) ?_ v
  intro q j
  rw [add_halves] at j
  exact bad q (SchwingerSmears.compact_ball j) (j.trans k)

end
end FromAxioms.SchwingerUniqueness
