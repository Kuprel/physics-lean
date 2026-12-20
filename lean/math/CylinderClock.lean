import math.CylinderDictionary

/-!
# Coherent two-level probes in each packet sector

The two levels are the vacuum and the lowest scalar packet. The generator
is evaluated on the actual embedded spin, including a domain proof.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open PacketFamily EventGeometry.Feedback
open scoped InnerProductSpace ComplexConjugate

def center : Site := ⟨0, by simp, 1⟩
def primary : Preparation := some (0,center)

theorem drift_center (t : ℝ) : drift t center = center := by simp [drift, center]

theorem phase_nat (d : ℕ) (t : ℝ) : phase t ^ d = phase (d*t) := by
  induction d with
  | zero => simp [phase]
  | succ d ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, phase_sum]

def gap (p : ℕ) : ℝ := ((p+2:ℕ):ℝ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p : ℕ}
  {f : Option Site → H}

def clock (a : Preparation → H) (s : Spin) : space a :=
  s.ground • state a none + s.excited • state a primary

theorem clock_overlap (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) (s w : Spin) :
    ⟪clock (evolve p f) s,clock (evolve p f) w⟫_ℂ = s.overlap w := by
  have h (i j : Preparation) :
      ⟪state (evolve p f) i, state (evolve p f) j⟫_ℂ = timeKernel p i j := evolve_gram e i j
  simp only [clock,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,h]
  simp [primary,timeKernel,kernel,ratio,drift,center,phase,Spin.overlap, mul_comm]

theorem clock_norm (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) (s : Spin) :
    ‖clock (evolve p f) s‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), clock_overlap e, Spin.overlap,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_add, s.normalized, Complex.ofReal_one, RCLike.one_re, Real.sqrt_one]

theorem map_clock {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {a : Preparation → H} {b : Preparation → K} {U : space a ≃ₗᵢ[ℂ] space b}
    (hU : ∀ i, U (state a i) = state b i) (s : Spin) : U (clock a s) = clock b s := by
  rw [clock, clock, map_add, map_smul, map_smul, hU, hU]

theorem send_clock (p : ℕ) (s : Spin) :
    correspondence p (clock (inside p) s) = clock (outside p) s :=
  map_clock (send_state p) s

variable [CompleteSpace H] (h : Stationary translations (evolve p f))

theorem primary_phase (t : ℝ) :
    (flow h).U t (state (evolve p f) primary) =
      phase (gap p*t) • state (evolve p f) primary := by
  rw [flow_state]
  apply Subtype.ext
  change evolve p f (advance t primary) = phase (gap p*t) • evolve p f primary
  simp only [primary, advance, Option.map_some, add_zero, evolve, drift_center, phase_nat, gap]
  simp [phase]

theorem clock_motion (s : Spin) (t : ℝ) :
    (flow h).U t (clock (evolve p f) s) = clock (evolve p f) (s.turn (gap p*t)) := by
  simp only [clock, map_add, map_smul, fixed_vacuum, primary_phase, Spin.turn, smul_smul,
    mul_comm s.excited]

def reading {a : Preparation → H} (r : Stationary translations a) (s : Spin) (t : ℝ) : ℝ :=
  Complex.normSq ⟪clock a s,(flow r).U t (clock a s)⟫_ℂ

theorem clock_reading (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) (s : Spin) (t : ℝ) :
    reading h s t = fringe s.chance (gap p*t) := by
  rw [reading, clock_motion, clock_overlap e]
  exact s.born _

def excitedPart (p : ℕ) (a : Preparation → H) (s : Spin) : space a :=
  ((gap p : ℂ)*s.excited) • state a primary

theorem clock_graph (s : Spin) :
    (clock (evolve p f) s, excitedPart p (evolve p f) s) ∈ (Stone.generator (flow h)).graph := by
  have a : HasDerivAt (fun t : ℝ => gap p*t) (gap p) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul (gap p)
  have b : HasDerivAt (fun t => (flow h).U t (clock (evolve p f) s))
      (-Complex.I • excitedPart p (evolve p f) s) 0 := by
    simp_rw [clock_motion]
    apply ((((phase_rate a).mul_const s.excited).smul_const
      (state (evolve p f) primary)).const_add (s.ground • state (evolve p f) none)).congr_deriv
    simp only [excitedPart, mul_zero, show phase 0 = 1 by simp [phase],
      mul_one, smul_smul, mul_assoc]
  let x : (Stone.generator (flow h)).domain := ⟨_,b.differentiableAt⟩
  exact (Stone.generator (flow h)).mem_graph_iff.mpr ⟨x,rfl,
    smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)
      ((Stone.at_zero (flow h) x).unique b)⟩

omit [CompleteSpace H] in
theorem clock_energy (e : ∀ i j, ⟪f i,f j⟫_ℂ = gramValue p i j) (s : Spin) :
    (⟪clock (evolve p f) s, excitedPart p (evolve p f) s⟫_ℂ).re = gap p*s.chance := by
  have a (i j : Preparation) :
      ⟪state (evolve p f) i, state (evolve p f) j⟫_ℂ = timeKernel p i j := evolve_gram e i j
  rw [← s.mean (gap p)]
  simp only [clock,excitedPart,inner_add_left,inner_smul_left,inner_smul_right,a]
  simp [primary,timeKernel,kernel,ratio,drift,center,phase,Spin.energy,mul_left_comm]
  ring

end
end Theory.Cylinder

