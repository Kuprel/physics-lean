import FromAxioms.UniversalWard

/-!
# Gauge invariance of a chiral fermion measure

For a weight q, each magnetic plane has one unpaired band with
⌊A |q|⌋ states at area A in flux units. The two planes have the
same orientation. Each may also have arbitrarily many paired states.
A separate gravitational probe contributes the two kernel dimensions
per unit four-volume. Nonzero modes there may be paired arbitrarily.

We compute the change of the determinant line under a constant gauge
rotation that fixes the background. A rotation by θ/A² gives a finite
test in the large area limit. The four charge sums are consequences of
invariance. They are absent from the definition of the measure. The
band counts and the availability of the probes are physical inputs.
-/
namespace FromAxioms.ChiralMeasure
open Matrix Filter Topology Charges AnomalyTraces ChiralRegulator
noncomputable section

structure Regulator where
  first : ℕ → ℝ → ℕ
  second : ℕ → ℝ → ℕ
  paired : ℕ → ℝ → ℕ

def area (n : ℕ) := (n:ℝ) + 1
def band (n : ℕ) (q : ℝ) := ⌊area n * |q|⌋₊

theorem degeneracy (q : ℝ) :
    Tendsto (fun n => (band n q : ℝ) / area n) atTop (𝓝 |q|) := by
  have ht : Tendsto area atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by unfold area; linarith)
      tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := |q|)).sub (tendsto_inv_atTop_zero.comp ht)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have hp : 0 < area n := by unfold area; positivity
    change |q| - (area n)⁻¹ ≤ _
    rw [le_div_iff₀ hp,sub_mul,inv_mul_cancel₀ hp.ne']
    unfold band
    linarith [Nat.lt_floor_add_one (area n * |q|)]
  · intro n
    have hp : 0 < area n := by unfold area; positivity
    rw [div_le_iff₀ hp,mul_comm]
    exact Nat.floor_le (by positivity)

def rotation (q θ : ℝ) := Complex.exp (Complex.I * q * θ)

theorem add (x y θ : ℝ) :
    rotation x θ * rotation y θ = rotation (x+y) θ := by
  rw [rotation,rotation,rotation,← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

/-- The ordinary determinant of a rotation on a mode space. -/
def jacobian (I : Type) [Fintype I] [DecidableEq I] (q θ : ℝ) :=
  (Matrix.diagonal (fun _ : I => rotation q θ)).det

theorem volume (I : Type) [Fintype I] [DecidableEq I] (q θ : ℝ) :
    jacobian I q θ = rotation (Fintype.card I * q) θ := by
  simp only [jacobian,det_diagonal,Finset.prod_const,Finset.card_univ,rotation,
    ← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

variable (R : Regulator) (B : Background)

/-- Even and odd gradings in the tensor product of the two planes.
Reversing charge exchanges the two plane gradings simultaneously. -/
abbrev EvenModes (n : ℕ) (q : ℝ) :=
  (Fin (R.first n q + band n q) × Fin (R.second n q + band n q)) ⊕
  (Fin (R.first n q) × Fin (R.second n q)) ⊕
  (Fin B.plus × Fin (n+1) × Fin (n+1)) ⊕ Fin (R.paired n q)

abbrev OddModes (n : ℕ) (q : ℝ) :=
  (Fin (R.first n q + band n q) × Fin (R.second n q)) ⊕
  (Fin (R.first n q) × Fin (R.second n q + band n q)) ⊕
  (Fin B.minus × Fin (n+1) × Fin (n+1)) ⊕ Fin (R.paired n q)

def mode (n : ℕ) (h q θ : ℝ) :=
  jacobian (EvenModes R B n q) (h*q) (θ / area n ^ 2) *
  jacobian (OddModes R B n q) (-(h*q)) (θ / area n ^ 2)

def density (n : ℕ) (q : ℝ) :=
  q * (((band n q : ℝ) / area n)^2 + ChiralRegulator.index B)

theorem compute (n : ℕ) (h q θ : ℝ) :
    mode R B n h q θ = rotation (h * density B n q) θ := by
  rw [mode,volume,volume,add]
  have ha : area n ≠ 0 := by unfold area; positivity
  have he : (Fintype.card (EvenModes R B n q):ℝ) * (h*q) +
      (Fintype.card (OddModes R B n q):ℝ) * -(h*q) =
      h * density B n q * area n ^ 2 := by
    simp only [EvenModes,OddModes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      density,ChiralRegulator.index]
    push_cast
    unfold area
    field_simp
    ring
  rw [he,rotation,rotation]
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr ha]

theorem density_limit (q : ℝ) :
    Tendsto (fun n => density B n q) atTop (𝓝 (q^3 + ChiralRegulator.index B * q)) := by
  have h := (((degeneracy q).pow 2).add_const (ChiralRegulator.index B)).const_mul q
  rw [sq_abs,show q * (q^2 + ChiralRegulator.index B) =
    q^3 + ChiralRegulator.index B * q by ring] at h
  exact h

def multiplet (n : ℕ) (a b u t θ : ℝ) (k : Kind) :=
  let j := fun q => mode R B n (k.hand : ℝ) q θ
  let w := fun x => if k.partners = 2 then j (x+u) * j (x-u) else j x
  let y := t*k.Y
  if k.colours = 3 then w (y+a) * w (y+b) * w (y-a-b) else w y

def measure (n : ℕ) (a b u t θ : ℝ) (l : List Kind) :=
  (l.map (multiplet R B n a b u t θ)).prod

private theorem single (n : ℕ) (a b u t θ : ℝ) (k : Kind) :
    multiplet R B n a b u t θ k =
      rotation (weights k (density B n) a b u t) θ := by
  unfold multiplet weights
  split_ifs <;> simp only [compute,add,mul_add]

theorem character (n : ℕ) (a b u t θ : ℝ) (l : List Kind) :
    measure R B n a b u t θ l =
      rotation ((l.map fun k => weights k (density B n) a b u t).sum) θ := by
  induction l with
  | nil => simp [measure,rotation]
  | cons k ks ih =>
    unfold measure at *
    rw [List.map_cons,List.prod_cons,single,ih,add,List.map_cons,List.sum_cons]

theorem limit (a b u t θ : ℝ) (l : List Kind) :
    Tendsto (fun n => measure R B n a b u t θ l) atTop
      (𝓝 (rotation (anomaly l a b u t (ChiralRegulator.index B)) θ)) := by
  have hs (k : Kind) :
      Tendsto (fun n => weights k (density B n) a b u t) atTop
        (𝓝 (weights k (fun q => q^3 + ChiralRegulator.index B * q) a b u t)) := by
    unfold weights
    split_ifs <;> repeat' first | apply Tendsto.const_mul | apply Tendsto.add |
      exact density_limit B _
  have ht : Tendsto (fun n => (l.map fun k => weights k (density B n) a b u t).sum)
      atTop (𝓝 (anomaly l a b u t (ChiralRegulator.index B))) := by
    induction l with
    | nil => exact tendsto_const_nhds
    | cons k ks ih => exact (hs k).add ih
  simp_rw [character]
  exact ((ht.ofReal.const_mul Complex.I).mul_const (θ:ℂ)).cexp

/-- Any choice of nonzero normalization on the determinant line.
A background-dependent counterterm multiplies both sides by the
same factor since the tested rotations fix the background. -/
def invariant (l : List Kind) (a b u t : ℝ) : Prop :=
  ∃ (x : ℕ → ℂ) (v : ℂ), v ≠ 0 ∧ Tendsto x atTop (𝓝 v) ∧
    ∀ θ : ℝ, Tendsto (fun n => measure R B n a b u t θ l * x n) atTop (𝓝 v)

theorem invariant_iff (l : List Kind) (a b u t : ℝ) :
    invariant R B l a b u t ↔ anomaly l a b u t (ChiralRegulator.index B) = 0 := by
  constructor
  · rintro ⟨x,v,hv,hx,h⟩
    let d := anomaly l a b u t (ChiralRegulator.index B)
    have he (θ : ℝ) : rotation d θ = 1 :=
      (mul_eq_right₀ hv).mp (tendsto_nhds_unique ((limit R B a b u t θ l).mul hx) (h θ))
    change d = 0
    by_contra hd
    have hh := he (Real.pi/d)
    rw [rotation,Complex.ofReal_div, mul_assoc,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hd),mul_comm,Complex.exp_pi_mul_I] at hh
    norm_num at hh
  · intro h
    refine ⟨fun _ => 1,1,one_ne_zero,tendsto_const_nhds,fun θ => ?_⟩
    simpa [h,rotation] using limit R B a b u t θ l

variable (C : Background) (l : List Kind)

def consistent := ∀ a b u t : ℝ, invariant R B l a b u t ∧ invariant R C l a b u t

/-- The two background indices determine the whole affine dependence.
This also detects a pure colour anomaly, which is independent of the
four mixed and hypercharge conditions. -/
theorem criterion (hl : Allowed l) (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C) :
    consistent R B C l ↔ Cancel l := by
  unfold consistent
  simp_rw [invariant_iff]
  constructor
  · intro h a b u t r
    obtain ⟨hb,hc⟩ := h a b u t
    rw [polynomial l hl] at hb hc ⊢
    apply (mul_eq_zero.mp (show (ChiralRegulator.index B - ChiralRegulator.index C) *
      (anomaly l a b u 0 0 + 6*t*(a^2+a*b+b^2)*strongSum l +
        6*t*u^2*weakSum l + t*r*gravitySum l + t^3*cubicSum l) = 0 from ?_)).resolve_left
        (sub_ne_zero.mpr hi)
    linear_combination (r - ChiralRegulator.index C) * hb +
      (ChiralRegulator.index B - r) * hc
  · intro h a b u t
    exact ⟨h a b u t _,h a b u t _⟩

/-- MapID gauge-anomaly-cancellation. -/
theorem gauge_anomaly_cancellation (hl : Allowed l)
    (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C)
    (gauge : consistent R B C l) :
    strongSum l = 0 ∧ weakSum l = 0 ∧ gravitySum l = 0 ∧ cubicSum l = 0 :=
  ((cancel_iff l hl).mp ((criterion R B C l hl hi).mp gauge)).2

/-- For the minimal family the measure criterion is attainable. -/
theorem family_iff (hi : ChiralRegulator.index B ≠ ChiralRegulator.index C) (q e : ℝ) :
    consistent R B C (family q e) ↔ q = 2/3 ∧ e = -1 := by
  have ha : Allowed (family q e) := by
    intro k hk
    simp [family] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp
  rw [criterion R B C _ ha hi,family_cancel]

end
end FromAxioms.ChiralMeasure
