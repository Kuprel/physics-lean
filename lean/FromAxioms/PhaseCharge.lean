import FromAxioms.FieldCharge

/-!
# Global phase rotations and the canonical charge

For a complex field, differentiate the phase action and its cotangent
lift. Show that the integral of the Noether density has Hamiltonian
vector field equal to this infinitesimal action. Keep the spatial flux
in the balance law until imposing isolation.
-/

namespace FromAxioms.PhaseCharge
noncomputable section
open FieldAction FieldEuler FieldNoether FieldCharge MeasureTheory Set
open scoped ContDiff

abbrev Dual := ℂ →L[ℝ] ℝ
def phase (q t : ℝ) := Complex.exp (t • (Complex.I * q))
def rotate (q t : ℝ) := ContinuousLinearMap.mul ℝ ℂ (phase q t)
def velocity (q : ℝ) := ContinuousLinearMap.mul ℝ ℂ (Complex.I * q)

theorem phase_add (q t s : ℝ) : phase q (t+s) = phase q t * phase q s := by
  rw [phase,phase,phase,add_smul,Complex.exp_add]

theorem phase_rate (q : ℝ) : HasDerivAt (phase q) (Complex.I * q) 0 := by
  simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (Complex.I * q)).cexp

theorem rotate_rate (q : ℝ) : HasDerivAt (rotate q) (velocity q) 0 :=
  (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 (phase_rate q)

theorem rotate_zero (q : ℝ) : rotate q 0 = ContinuousLinearMap.id ℝ ℂ := by
  ext z
  change phase q 0 * z = z
  simp [phase]

def action (q t : ℝ) (x : ℂ × Dual) := (rotate q t x.1,x.2.comp (rotate q (-t)))
def tangent (q : ℝ) (x : ℂ × Dual) := (velocity q x.1,-x.2.comp (velocity q))

theorem phase_flow (q : ℝ) (x : ℂ × Dual) :
    action q 0 x = x ∧ HasDerivAt (fun t => action q t x) (tangent q x) 0 := by
  constructor
  · simp [action,rotate_zero]
  have h : HasDerivAt (fun t => rotate q (-t)) (-(velocity q)) 0 := by
    simpa using! (show HasDerivAt (rotate q) (velocity q) (-0) by
      rw [neg_zero];exact rotate_rate _).scomp 0 (hasDerivAt_id' (0:ℝ)).neg
  have hp := ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ x.2).hasFDerivAt.comp_hasDerivAt 0 h)
  rw [map_neg] at hp
  have hx := (rotate_rate q).clm_apply (hasDerivAt_const (0:ℝ) x.1)
  rw [map_zero,add_zero] at hx
  exact hx.prodMk hp

theorem canonical (q t : ℝ) (x : ℂ × Dual) :
    (action q t x).2 (action q t x).1 = x.2 x.1 := by
  change x.2 (phase q (-t) * (phase q t * x.1)) = _
  rw [← mul_assoc,← phase_add,neg_add_cancel]
  simp [phase]

variable {n : ℕ} {L : Jet (n+1) ℂ → ℝ} {u : X (n+1) → ℂ}

def Invariant (L : Jet (n+1) ℂ → ℝ) (q : ℝ) :=
  ∀ t z, L (act (rotate q t) z) = L z

def symmetry {q : ℝ} (h : Invariant L q) : Symmetry L (velocity q) :=
  ⟨rotate q,rotate_zero q,rotate_rate q,h⟩

def current (q : ℝ) (L : Jet (n+1) ℂ → ℝ) (u : X (n+1) → ℂ) :=
  internal L u (velocity q)

theorem conservation (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (s : Stationary L u) {q : ℝ} (h : Invariant L q) {a b : X (n+1)} (hab : a ≤ b) :
    (∀ x, div (current q L u) x = 0) ∧ Balanced (current q L u) a b :=
  ⟨(conserved hL hu s (symmetry h)).2,rotations a b hL hu hab s (symmetry h)⟩


end
end FromAxioms.PhaseCharge

/-! ## The Hamiltonian generator on a spatial slice -/

namespace FromAxioms.PhaseCharge
noncomputable section
open FieldAction FieldEuler FieldNoether FieldCharge MeasureTheory Set
open scoped ContDiff

variable {n : ℕ}
abbrev Data (n : ℕ) := X n → ℂ × Dual

def density (q : ℝ) (z : ℂ × Dual) := z.2 (velocity q z.1)
def symplectic (z w : ℂ × Dual) := w.2 z.1 - z.2 w.1
def total (q : ℝ) (S : Set (X n)) (z : Data n) := ∫ x in S, density q (z x)
def omega (S : Set (X n)) (z w : Data n) := ∫ x in S, symplectic (z x) (w x)

theorem density_add (q t : ℝ) (z w : ℂ × Dual) :
    density q (z + t • w) =
      density q z + t * symplectic (tangent q z) w + t^2 * density q w := by
  simp only [density,symplectic,tangent,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,map_add,map_smul,add_apply,smul_apply,neg_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

/-- Hamilton's generator identity dQ(w) = Ω(X,w), for arbitrary
continuous variations of both canonical data on a compact slice. -/
theorem generator (q : ℝ) {S : Set (X n)} (hs : IsCompact S) {z w : Data n}
    (hz : Continuous z) (hw : Continuous w) :
    HasDerivAt (fun t : ℝ => total q S (z + t • w))
      (omega S (tangent q ∘ z) w) 0 := by
  have hd {y : Data n} (hy : Continuous y) : IntegrableOn (fun x => density q (y x)) S := by
    apply ContinuousOn.integrableOn_compact hs
    exact (hy.snd.clm_apply ((velocity q).continuous.comp hy.fst)).continuousOn
  have hi : IntegrableOn (fun x => symplectic (tangent q (z x)) (w x)) S := by
    apply ContinuousOn.integrableOn_compact hs
    simp only [symplectic,tangent,neg_apply,ContinuousLinearMap.comp_apply]
    exact ((hw.snd.clm_apply ((velocity q).continuous.comp hz.fst)).sub
      (hz.snd.clm_apply ((velocity q).continuous.comp hw.fst)).neg).continuousOn
  have he (t : ℝ) : total q S (z + t • w) = total q S z +
      t * omega S (tangent q ∘ z) w + t^2 * total q S w := by
    simp only [total,omega,Function.comp_apply,Pi.add_apply,Pi.smul_apply,density_add]
    have hj : IntegrableOn (fun x => density q (z x) + t * symplectic (tangent q (z x)) (w x)) S :=
      (hd hz).add (hi.const_mul t)
    rw [integral_add hj ((hd hw).const_mul _),
      integral_add (hd hz) (hi.const_mul _),integral_const_mul,integral_const_mul]
  simp_rw [he]
  simpa using! (((hasDerivAt_const (0:ℝ) (total q S z)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (omega S (tangent q ∘ z) w))).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (total q S w)))

def slice (L : Jet (n+1) ℂ → ℝ) (u : X (n+1) → ℂ) (t : ℝ) : Data n :=
  fun x => let y := (0 : Fin (n+1)).insertNth t x
           (u y,momentum L u 0 y)

def box (a b : X (n+1)) :=
  Icc (a ∘ (0 : Fin (n+1)).succAbove) (b ∘ (0 : Fin (n+1)).succAbove)

theorem noether (q : ℝ) (L : Jet (n+1) ℂ → ℝ) (u : X (n+1) → ℂ) (a b : X (n+1)) (t : ℝ) :
    total q (box a b) (slice L u t) = charge (current q L u) a b t := rfl

theorem slice_continuous {L : Jet (n+1) ℂ → ℝ} {u : X (n+1) → ℂ}
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (t : ℝ) : Continuous (slice L u t) := by
  have h : Continuous (fun x : X n => Fin.insertNth (α := fun _ => ℝ) (0 : Fin (n+1)) t x) :=
    Continuous.finInsertNth (A := fun _ => ℝ) (0 : Fin (n+1)) continuous_const continuous_id
  exact (hu.continuous.comp h).prodMk ((momentum_smooth hL hu 0).continuous.comp h)


/-- The generator evaluated on the canonical data is the conserved
charge on an isolated box. No periodic boundary condition is required. -/
theorem phase_generator {L : Jet (n+1) ℂ → ℝ} {u : X (n+1) → ℂ}
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (s : Stationary L u)
    {q : ℝ} (h : Invariant L q) {a b : X (n+1)} (hab : a ≤ b)
    (flux : outward (current q L u) a b = 0) :
    (∀ x, div (current q L u) x = 0) ∧
    total q (box a b) (slice L u (b 0)) = total q (box a b) (slice L u (a 0)) ∧
    ∀ t, total q (box a b) (slice L u t) = charge (current q L u) a b t ∧
      ∀ w : Data n, Continuous w →
        HasDerivAt (fun r : ℝ => total q (box a b) (slice L u t + r • w))
          (omega (box a b) (tangent q ∘ slice L u t) w) 0 := by
  obtain ⟨hd,hc⟩ := conservation hL hu s h hab
  refine ⟨hd,?_,fun t => ⟨rfl,fun _ hw =>
    generator q isCompact_Icc (slice_continuous hL hu t) hw⟩⟩
  rw [noether,noether,hc,flux,sub_zero]


end
end FromAxioms.PhaseCharge
